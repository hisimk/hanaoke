/* 鼻カラ交響曲 — ボイパ（口でやる打楽器）の検出（AIなし：音の特徴の計算＋ルール／本人の音の登録による近傍判定）
   参考：ボイパ分類の研究（ゼロ交差率やスペクトルの特徴だけで、ドン・パン・ツの3種類を高精度に分けられる）、
   本人の音を先に登録する方式（Query by Vocal Percussion）。 */
'use strict';
const HanaPerc = (() => {
  const SR = 32000, N = 1024, HOP = 256;
  const TYPES = ['kick', 'snare', 'hat', 'open'];
  const LABEL = { kick: 'ドン', snare: 'パン', hat: 'ツ', open: 'シャー' };

  async function toMono(buf) {
    const len = Math.ceil(buf.duration * SR);
    const off = new OfflineAudioContext(1, len, SR);
    const s = off.createBufferSource(); s.buffer = buf; s.connect(off.destination); s.start();
    return (await off.startRendering()).getChannelData(0);
  }

  // 高速フーリエ変換（2のべき乗・その場で計算）
  function fft(re, im) {
    const n = re.length;
    for (let i = 1, j = 0; i < n; i++) {
      let bit = n >> 1; for (; j & bit; bit >>= 1) j ^= bit; j ^= bit;
      if (i < j) { [re[i], re[j]] = [re[j], re[i]]; [im[i], im[j]] = [im[j], im[i]]; }
    }
    for (let len = 2; len <= n; len <<= 1) {
      const ang = -2 * Math.PI / len, wr = Math.cos(ang), wi = Math.sin(ang);
      for (let i = 0; i < n; i += len) {
        let cr = 1, ci = 0;
        for (let k = 0; k < len / 2; k++) {
          const ar = re[i + k], ai = im[i + k], br = re[i + k + len / 2] * cr - im[i + k + len / 2] * ci, bi = re[i + k + len / 2] * ci + im[i + k + len / 2] * cr;
          re[i + k] = ar + br; im[i + k] = ai + bi; re[i + k + len / 2] = ar - br; im[i + k + len / 2] = ai - bi;
          const t = cr * wr - ci * wi; ci = cr * wi + ci * wr; cr = t;
        }
      }
    }
  }

  function stft(x) {
    const frames = Math.max(0, Math.floor((x.length - N) / HOP));
    const win = new Float32Array(N); for (let i = 0; i < N; i++) win[i] = 0.5 - 0.5 * Math.cos(2 * Math.PI * i / (N - 1));
    const mags = new Array(frames), energy = new Float32Array(frames);
    const re = new Float32Array(N), im = new Float32Array(N);
    for (let f = 0; f < frames; f++) {
      const o = f * HOP;
      for (let i = 0; i < N; i++) { re[i] = x[o + i] * win[i]; im[i] = 0; }
      fft(re, im);
      const m = new Float32Array(N / 2); let e = 0;
      for (let k = 0; k < N / 2; k++) { m[k] = Math.hypot(re[k], im[k]); e += m[k] * m[k]; }
      mags[f] = m; energy[f] = e;
    }
    return { mags, energy, frames };
  }

  // スペクトルの変化（増えた分だけ）から音の出だしを見つける
  function onsets(S) {
    const { mags, frames, energy } = S; const flux = new Float32Array(frames);
    for (let f = 1; f < frames; f++) {
      let s = 0; const a = mags[f], b = mags[f - 1];
      for (let k = 2; k < N / 2; k++) { const d = Math.log1p(10 * a[k]) - Math.log1p(10 * b[k]); if (d > 0) s += d; }
      flux[f] = s;
    }
    const eMax = Math.max(...energy) || 1;
    const out = []; let last = -1e9;
    for (let f = 3; f < frames - 3; f++) {
      let lo = Math.max(0, f - 16), hi = Math.min(frames, f + 4), sum = 0, sq = 0;
      for (let k = lo; k < hi; k++) { sum += flux[k]; sq += flux[k] * flux[k]; }
      const mean = sum / (hi - lo), sd = Math.sqrt(Math.max(0, sq / (hi - lo) - mean * mean));
      const isPeak = flux[f] >= flux[f - 1] && flux[f] >= flux[f + 1] && flux[f] >= flux[f - 2] && flux[f] >= flux[f + 2];
      // 立ち上がった直後の音量（2〜3フレーム先）も見る
      const eAfter = Math.max(energy[f], energy[f + 1], energy[f + 2]);
      // 低い音（ドン）は変化の幅が小さいので、音量の急増でも拾う
      const ratio = (energy[f + 1] + 1e-12) / (energy[f - 2] + 1e-12);
      const ratioPeak = ratio > 4 && ratio >= (energy[f] + 1e-12) / (energy[f - 3] + 1e-12) && ratio >= (energy[f + 2] + 1e-12) / (energy[f - 1] + 1e-12) && energy[f + 1] > eMax * 0.01;
      if (((isPeak && flux[f] > mean + 0.9 * sd && flux[f] > 3) || ratioPeak) && eAfter > eMax * 0.002 && f - last >= 6) { out.push(f); last = f; }
    }
    return out;
  }

  const bin = hz => Math.round(hz * N / SR);
  // 1発ごとの特徴：低音の割合・高音の割合・重心・雑音っぽさ・ゼロ交差率・減衰の速さ・強さ
  function features(x, S, f, fEnd) {
    const { mags, energy } = S;
    const A = Math.min(fEnd, f + 6);                 // 出だし 約48ms
    const spec = new Float32Array(N / 2);
    for (let g = f; g < A; g++) for (let k = 0; k < N / 2; k++) spec[k] += mags[g][k] * mags[g][k];
    let tot = 0, low = 0, mid = 0, high = 0, cen = 0, lg = 0, cnt = 0, ar = 0;
    for (let k = 1; k < N / 2; k++) {
      const v = spec[k], hz = k * SR / N; tot += v; cen += v * hz;
      if (hz < 220) low += v; else if (hz < 3000) mid += v; if (hz > 5000) high += v;
      if (hz > 100 && hz < 12000) { lg += Math.log(v + 1e-12); ar += v; cnt++; }
    }
    tot = tot || 1e-12;
    const flat = Math.exp(lg / cnt) / (ar / cnt + 1e-12);
    // ゼロ交差率（最初の40ms）
    let z = 0; const s0 = f * HOP, s1 = Math.min(x.length - 1, s0 + Math.round(0.04 * SR));
    for (let i = s0 + 1; i < s1; i++) if ((x[i] >= 0) !== (x[i - 1] >= 0)) z++;
    const zcr = z / Math.max(1, s1 - s0);
    // 減衰：ピークから1/10になるまでの時間
    let pk = 0, pf = f; for (let g = f; g < Math.min(fEnd, f + 6); g++) if (energy[g] > pk) { pk = energy[g]; pf = g; }
    let dec = pf; while (dec < fEnd && dec < pf + 60 && energy[dec] > pk * 0.1) dec++;
    return { low: low / tot, mid: mid / tot, high: high / tot, cen: cen / tot, flat, zcr, decay: (dec - pf) * HOP / SR, peak: pk };
  }

  // 本人の登録がないときの判定ルール
  function ruleClass(F) {
    if (F.low > 0.28 || (F.cen < 650 && F.high < 0.15)) return 'kick';
    if (F.high > 0.32 && F.cen > 3500) return F.decay > 0.1 ? 'open' : 'hat';
    if (F.cen > 5200 && F.zcr > 0.25) return F.decay > 0.1 ? 'open' : 'hat';
    return 'snare';
  }
  const vec = F => [Math.log(F.cen + 1), F.low * 3, F.high * 3, Math.log(F.flat + 1e-4) * 0.5, F.zcr * 4, Math.log(F.decay + 0.01)];
  // 登録した音（各種類の見本）に一番近いものを選ぶ（k近傍）
  function knnClass(F, model) {
    const v = vec(F), { mean, sd, samples } = model;
    const z = v.map((a, i) => (a - mean[i]) / (sd[i] || 1));
    const d = samples.map(s => ({ type: s.type, d: s.z.reduce((acc, b, i) => acc + (b - z[i]) ** 2, 0) })).sort((a, b) => a.d - b.d);
    const votes = {}; d.slice(0, 3).forEach((o, i) => votes[o.type] = (votes[o.type] || 0) + (3 - i));
    let best = d[0].type; Object.entries(votes).forEach(([t, v]) => { if (v > (votes[best] || 0)) best = t; });
    // 「シャー」の登録がない場合は、ハイハットの長いものをシャーとする
    if (best === 'hat' && !samples.some(s => s.type === 'open') && F.decay > 0.12) best = 'open';
    return best;
  }
  function buildModel(registered) {          // registered: {kick:[F...], snare:[...], hat:[...], open:[...]}
    const all = []; Object.entries(registered).forEach(([type, fs]) => fs.forEach(F => all.push({ type, v: vec(F) })));
    if (all.length < 3) return null;
    const D = all[0].v.length, mean = new Array(D).fill(0), sd = new Array(D).fill(0);
    all.forEach(a => a.v.forEach((x, i) => mean[i] += x / all.length));
    all.forEach(a => a.v.forEach((x, i) => sd[i] += (x - mean[i]) ** 2 / all.length));
    for (let i = 0; i < D; i++) sd[i] = Math.sqrt(sd[i]) || 1;
    return { mean, sd, samples: all.map(a => ({ type: a.type, z: a.v.map((x, i) => (x - mean[i]) / sd[i]) })) };
  }

  /* 録音全体から打楽器の音を取り出す。pitch（鼻歌の音の高さの解析結果）があれば、歌った音の出だしと区別する */
  async function analyze(buf, opts = {}) { return analyzeArray(await toMono(buf), opts); }
  function analyzeArray(x, opts = {}) {
    const S = stft(x);
    const on = onsets(S);
    const pk = Math.max(1e-9, ...on.map(f => S.energy[f + 1] || S.energy[f]));
    const ev = [];
    on.forEach((f, i) => {
      const fEnd = Math.min(S.frames, i < on.length - 1 ? on[i + 1] : f + 60, f + 60);
      const F = features(x, S, f, fEnd);
      const t = f * HOP / SR;
      // 声の高さがはっきり続く音は「歌」：打楽器から外す（ただし雑音っぽい音は打楽器）
      let voiced = 0, vdur = 0, vhz = 0;
      if (opts.pitch) {
        const { conf, hop, f0 } = opts.pitch; let n = 0;
        for (let tt = t + 0.01; tt < t + 0.12; tt += hop) { const k = Math.round(tt / hop); if (k < conf.length) { n++; if (conf[k] > 0.8) voiced++; } }
        voiced = n ? voiced / n : 0;
        // 声の高さが続く長さ（短い「ドゥ」はキック、長く続けば歌）
        let k = Math.round(t / hop), started = false, hz = [];
        for (; k < conf.length && k < Math.round((t + 0.6) / hop); k++) { if (conf[k] > 0.8) { started = true; vdur += hop; hz.push(f0[k]); } else if (started) break; }
        hz.sort((a, b) => a - b); vhz = hz.length ? hz[hz.length >> 1] : 0;
      }
      let type = ruleClass(F);
      if (opts.model) {
        // 登録した音で判定。ただし、はっきりした低音（ドン）と、はっきりした高い雑音（ツ）はルールを優先
        const k = knnClass(F, opts.model), sure = (type === 'kick' && F.low > 0.3) || ((type === 'hat' || type === 'open') && F.high > 0.5);
        if (!sure) type = k;
      }
      const melodic = voiced > 0.7 && F.flat < 0.12 && F.decay > 0.15;
      ev.push({ t, type, vel: Math.min(1, Math.sqrt(F.peak / pk) * 1.1), F, voiced, vdur, vhz, melodic });
    });
    return ev.filter(e => !e.melodic);
  }
  function sampleFeaturesArray(x, n = 6) {
    return analyzeArray(x, {}).sort((a, b) => b.F.peak - a.F.peak).slice(0, n).map(e => e.F);
  }
  // 登録用：短い録音の中の打音の特徴を返す（強い順に最大 n 個）
  async function sampleFeatures(buf, n = 6) {
    const ev = await analyze(buf, {});
    return ev.sort((a, b) => b.F.peak - a.F.peak).slice(0, n).map(e => e.F);
  }

  /* 鼻歌の録音に混ざったボイパを選ぶ：
     ・声の高さがない音（ツ・パン・シャー）か、低く短い「ドゥ」（キック）
     ・鼻歌の音と同じくらいはっきりした強さ（息つぎ・子音の小さな音は除く） */
  function fromHum(ev) {
    // ドンは「低音がほとんど（65%以上）・音の重心がとても低い（320Hz未満）」ものだけ。低く歌った鼻歌の音と区別するため
    const kickLike = e => e.F.low >= 0.65 && e.F.cen < 320;
    return ev.filter(e => e.vel >= (e.type === 'hat' || e.type === 'open' ? 0.28 : 0.45) && (kickLike(e) ? e.vdur < 0.2 : e.voiced < 0.3 && e.type !== 'kick')).map(e => {
      if (kickLike(e)) e.type = 'kick';
      return e;
    });
  }
  return { fromHum, analyze, analyzeArray, sampleFeaturesArray, sampleFeatures, buildModel, ruleClass, TYPES, LABEL };
})();
