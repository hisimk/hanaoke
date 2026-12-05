/* 鼻歌、大げさにします。— 音の読み取り・和音付け・編曲・演奏・楽譜化（AIなし・すべてブラウザ内の計算） v2
   参考：YIN/pYIN（音の高さ）、MySong（区間の音の滞在時間×和音の相性＋和音の流れを動的計画法で選ぶ）、
   映画音楽の和音（i→VI→III→VII、I→♭VI、i→IV、保続音など）、Cemgil らのリズム量子化（揺れを追う拍＋書きやすさ） */
'use strict';
const Hana = (() => {
  const NAMES_S = ['C', 'C#', 'D', 'D#', 'E', 'F', 'F#', 'G', 'G#', 'A', 'A#', 'B'];
  const NAMES_F = ['C', 'Db', 'D', 'Eb', 'E', 'F', 'Gb', 'G', 'Ab', 'A', 'Bb', 'B'];
  const clamp = (x, a, b) => Math.max(a, Math.min(b, x));
  const median = a => { const s = [...a].sort((x, y) => x - y); return s.length ? s[s.length >> 1] : 0; };
  const pcOf = m => ((Math.round(m) % 12) + 12) % 12;
  const maxOf = a => { let m = -Infinity; for (const v of a) if (v > m) m = v; return m; };

  /* ================= 1. 音の高さ（YIN ＋ オクターブの迷いを経路探索でならす） ================= */
  async function toMono16k(buf) {
    const len = Math.ceil(buf.duration * 16000);
    const off = new OfflineAudioContext(1, len, 16000);
    const src = off.createBufferSource(); src.buffer = buf; src.connect(off.destination); src.start();
    return (await off.startRendering()).getChannelData(0);
  }
  function pitchTrack(x, sr = 16000) {
    const W = 400, HOP = 200, tauMin = Math.floor(sr / 900), tauMax = Math.ceil(sr / 70);
    const frames = Math.max(0, Math.floor((x.length - W - tauMax - 2) / HOP));
    const f0 = new Float32Array(frames), conf = new Float32Array(frames), rms = new Float32Array(frames);
    const d = new Float32Array(tauMax + 2);
    for (let i = 0; i < frames; i++) {
      const o = i * HOP;
      let e = 0; for (let j = 0; j < W; j++) e += x[o + j] * x[o + j];
      rms[i] = Math.sqrt(e / W);
      let run = 0; d[0] = 1;
      for (let tau = 1; tau <= tauMax + 1; tau++) {
        let s = 0;
        for (let j = 0; j < W; j++) { const v = x[o + j] - x[o + j + tau]; s += v * v; }
        run += s; d[tau] = run > 0 ? s * tau / run : 1;
      }
      let best = -1, bestV = 1;
      for (let tau = tauMin + 1; tau < tauMax; tau++)
        if (d[tau] < 0.18 && d[tau] <= d[tau - 1] && d[tau] <= d[tau + 1]) { best = tau; bestV = d[tau]; break; }
      if (best < 0) for (let tau = tauMin + 1; tau < tauMax; tau++) if (d[tau] < bestV) { bestV = d[tau]; best = tau; }
      let tb = best;
      if (best > tauMin && best < tauMax) {
        const a = d[best - 1], b = d[best], c = d[best + 1], den = a - 2 * b + c;
        if (Math.abs(den) > 1e-9) tb = best + 0.5 * (a - c) / den;
      }
      f0[i] = sr / tb; conf[i] = 1 - bestV;
    }
    // オクターブ違い（半分・倍）の候補から、なめらかにつながる経路を選ぶ（pYIN の第2段の簡易版）
    const n = frames, rmax = maxOf(rms) || 1e-6;
    const cand = [0, -12, 12];
    let cost = [0, 2, 2], back = [];
    const mid = Array.from(f0, f => 69 + 12 * Math.log2(f / 440));
    let prev = null;
    for (let i = 0; i < n; i++) {
      const vo = conf[i] > 0.72 && rms[i] > rmax * 0.05;
      const nc = [], nb = [];
      for (let k = 0; k < 3; k++) {
        const m = mid[i] + cand[k]; const outOfRange = m < 36 || m > 88 ? 6 : 0;
        let bv = Infinity, bj = 0;
        for (let j = 0; j < 3; j++) {
          const pm = prev === null ? m : prev[j];
          const jump = vo && prev !== null ? Math.min(6, Math.abs(m - pm) / 3) : 0;
          const v = cost[j] + jump;
          if (v < bv) { bv = v; bj = j; }
        }
        nc.push(bv + (k ? 1.2 : 0) + outOfRange); nb.push(bj);
      }
      back.push(nb); cost = nc;
      prev = cand.map((c, k) => vo ? mid[i] + c : (prev ? prev[k] : mid[i] + c));
    }
    let k = cost.indexOf(Math.min(...cost));
    for (let i = n - 1; i >= 0; i--) { if (cand[k]) f0[i] *= Math.pow(2, cand[k] / 12); k = back[i][k]; }
    return { f0, conf, rms, hop: HOP / sr };
  }

  /* ================= 2. 音の高さ → 音符 ================= */
  function notesFromPitch(tr) {
    const { f0, conf, rms, hop } = tr, n = f0.length;
    const rmax = maxOf(rms) || 1e-6;
    const midi = new Float32Array(n), voiced = new Uint8Array(n);
    for (let i = 0; i < n; i++) {
      midi[i] = 69 + 12 * Math.log2(f0[i] / 440);
      voiced[i] = conf[i] > 0.72 && rms[i] > rmax * 0.05 && midi[i] > 35 && midi[i] < 90 ? 1 : 0;
    }
    // 1つ1つの瞬間で、1オクターブ上に読んでしまったものを直す。ざらついた声・ブレた声は倍音が強く、
    // 測る瞬間ごとに「本当の高さ」と「1オクターブ上」を行き来しやすい。前後の0.15秒の真ん中の高さから9半音以上離れていたら、12半音ずらす
    { const W = Math.round(0.15 / hop); const fixed = new Float32Array(midi);
      for (let i = 0; i < n; i++) { if (!voiced[i]) continue;
        const w = []; for (let k = -W; k <= W; k++) { const j = i + k; if (j >= 0 && j < n && voiced[j]) w.push(midi[j]); }
        if (w.length < 5) continue; const md = median(w), dv = midi[i] - md;
        if (Math.abs(dv) > 9) fixed[i] = midi[i] - 12 * Math.round(dv / 12); }
      for (let i = 0; i < n; i++) midi[i] = fixed[i];
      // 半分以上の瞬間が1オクターブ上に飛んでいると、真ん中の値自体がずれる。前後0.3秒に「ちょうど1オクターブ下」の瞬間が
      // 2割以上あれば、低い方が本当の高さとみなして下ろす（声の倍音で上に飛ぶ誤りの方がずっと多い）
      const W2 = Math.round(0.3 / hop); const low = new Float32Array(midi);
      for (let i = 0; i < n; i++) { if (!voiced[i]) continue; let c = 0, tot = 0;
        for (let k = -W2; k <= W2; k++) { const j = i + k; if (j < 0 || j >= n || !voiced[j]) continue; tot++; if (Math.abs(midi[j] - (midi[i] - 12)) < 1.5) c++; }
        if (tot >= 8 && c / tot >= 0.2) low[i] = midi[i] - 12; }
      for (let i = 0; i < n; i++) midi[i] = low[i]; }
    const mf = new Float32Array(n);
    for (let i = 0; i < n; i++) {
      const w = []; for (let k = -2; k <= 2; k++) { const j = i + k; if (j >= 0 && j < n && voiced[j]) w.push(midi[j]); }
      mf[i] = w.length ? median(w) : 0;
    }
    // 音の切れ目：声が続いている区間ごとに、高さの線を「平らな区間」の並びとして当てはめる（区間ごとの平均とのずれ＋区切り1つにつき罰点、を最小に）。
    // 速い駆け上がりの1音1音は区切れ、ゆっくりした高さの揺れでは区切らない。同じ高さの連続音は、音量のくぼみで分ける
    const SEG = notesFromPitch.cfg || { lam: 10, minLen: 6, dip: 0.65, mergeDiff: 0.5 };
    const notes = [];
    const regions = []; { let s0 = -1, last = -9; for (let i = 0; i < n; i++) { if (!voiced[i]) continue; if (s0 < 0 || i - last > 3) { if (s0 >= 0) regions.push([s0, last]); s0 = i; } last = i; } if (s0 >= 0) regions.push([s0, last]); }
    regions.forEach(([r0, r1]) => {
      const idx = []; for (let i = r0; i <= r1; i++) if (voiced[i]) idx.push(i);
      const L = idx.length; if (L < 3) return;
      const y = idx.map(i => mf[i]), S = [0], Q = [0];
      y.forEach((v, k) => { S.push(S[k] + v); Q.push(Q[k] + v * v); });
      const cost = (a, b) => { const m = b - a, su = S[b] - S[a]; return Q[b] - Q[a] - su * su / m; };
      const best = new Float64Array(L + 1).fill(Infinity), from = new Int32Array(L + 1); best[0] = 0;
      for (let e = 1; e <= L; e++) for (let st = Math.max(0, e - 400); st < e; st++) {
        const len = e - st; if (len < SEG.minLen && !(st === 0 && e === L)) continue;
        if (best[st] === Infinity) continue;
        const v = best[st] + cost(st, e) + SEG.lam; if (v < best[e]) { best[e] = v; from[e] = st; }
      }
      let cuts = []; if (best[L] === Infinity) cuts = [[0, L]]; else { let e = L; while (e > 0) { cuts.push([from[e], e]); e = from[e]; } cuts.reverse(); }
      // となりと高さがほとんど同じ区間はまとめる（音量のくぼみがあれば別の音＝同じ高さの連続音）
      const dipBetween = (a, b) => { let mx = 0, mn = Infinity; for (let k = Math.max(0, a - 6); k < Math.min(L, b + 6); k++) mx = Math.max(mx, rms[idx[k]]); for (let k = Math.max(0, a - 2); k < Math.min(L, a + 3); k++) mn = Math.min(mn, rms[idx[k]]); return mn < mx * SEG.dip; };
      const segs = [];
      cuts.forEach(([a, b]) => {
        const mean = (S[b] - S[a]) / (b - a), prev = segs[segs.length - 1];
        if (prev && Math.abs(prev.mean - mean) < SEG.mergeDiff && !dipBetween(a, a)) { prev.b = b; prev.mean = (S[b] - S[prev.a]) / (b - prev.a); }
        else segs.push({ a, b, mean });
      });
      // 1つの区間の中でも、音量がはっきりくぼんでまた上がる所は、同じ高さの音を2回歌ったとみなして分ける
      const final = [];
      segs.forEach(sg => {
        let start = sg.a;
        for (let k = sg.a + SEG.minLen; k < sg.b - SEG.minLen; k++) {
          const i = idx[k];
          let lo = Infinity, hiL = 0, hiR = 0;
          for (let q = k - 1; q <= k + 1; q++) lo = Math.min(lo, rms[idx[q]]);
          for (let q = Math.max(sg.a, k - 6); q < k; q++) hiL = Math.max(hiL, rms[idx[q]]);
          for (let q = k + 1; q < Math.min(sg.b, k + 7); q++) hiR = Math.max(hiR, rms[idx[q]]);
          if (lo < Math.min(hiL, hiR) * SEG.dip && rms[i] === lo && k - start >= SEG.minLen) { final.push([start, k]); start = k; }
        }
        final.push([start, sg.b]);
      });
      final.forEach(([a, b]) => { const c = { s: idx[a], last: idx[b - 1], p: y.slice(a, b), a: idx.slice(a, b).map(i => rms[i]) }; notes.push(c); });
    });
    let out = notes.map(c => ({
      t: c.s * hop, d: (c.last - c.s + 1) * hop, pf: median(c.p), amp: c.a.reduce((a, b) => a + b, 0) / c.a.length / rmax
    })).filter(x => x.d >= 0.07);
    // 歌の高さのずれ（A=440の半音の格子からのずれ）を取り除いてから丸める。
    // ・ずれは「円」で平均する（＋0.45と−0.45は同じ“ほぼ半音ずれ”なので、普通に平均すると0になってしまう）
    // ・歌っているうちに高さがずれていくので、前後4秒ずつの音で、音ごとにずれを出し直す（長い音ほど重く）
    const fracAng = x => 2 * Math.PI * (x.pf - Math.round(x.pf));
    const circ = list => { let c = 0, sn = 0; list.forEach(([a, w]) => { c += w * Math.cos(a); sn += w * Math.sin(a); }); return Math.atan2(sn, c) / (2 * Math.PI); };
    const gdev = circ(out.map(x => [fracAng(x), x.d]));
    const devs = out.map(x => {
      const near = out.filter(y => Math.abs(y.t - x.t) < 4).map(y => [fracAng(y), y.d]);
      let d = near.length >= 5 ? circ(near) : gdev;
      if (Math.abs(d - gdev) > 0.5) d += d > gdev ? -1 : 1;      // 全体のずれと同じ向きにそろえる
      return d;
    });
    // 歌っているうちに全体の高さが半音以上ゆっくり下がる（上がる）ことがある（伴奏なしで歌うと誰でも起きる）。
    // 「ずれ」は0.5で一周してしまうので、前の音のずれとつながるように1単位ずつ足し引きして、ゆっくりした変化として追いかける
    if (notesFromPitch.unwrap === true) for (let i = 1; i < devs.length; i++) { while (devs[i] - devs[i - 1] > 0.5) devs[i] -= 1; while (devs[i] - devs[i - 1] < -0.5) devs[i] += 1; }
    /* 2026-12-04 ユーザーの直し（採譜ラボ）で分かったこと：音ごとに「半音の格子からのずれ」を出して引くと、
       歌い手が0.4〜0.6半音ずれて歌った所で、半音の上下を逆に読んでしまう（38音中 正しいのは13音だった）。
       ずれを引かず、歌った高さのまま丸める方が正しい（28音）。ゆっくりしたずれは、調を手がかりにする retune が補正50以上で追いかける */
    if (notesFromPitch.localTune) out.forEach((x, i) => { x.pf -= devs[i]; x.tune = devs[i]; });
    else out.forEach(x => { x.tune = 0; });
    for (let i = 1; i < out.length - 1; i++) {
      const a = out[i - 1].pf, b = out[i].pf, c = out[i + 1].pf;
      if (Math.abs(b - a) > 9 && Math.abs(b - c) > 9 && out[i].d < 0.25) out[i].pf += (b > a ? -12 : 12);
    }
    // すき間なくつながった、ごく短い音（音をすべらせた途中・1つの音の分裂）は、となりの音にまとめる
    for (let k = 0; k < 2; k++) for (let i = 0; i < out.length; i++) {
      const x = out[i]; if (x.d >= 0.1) continue;
      const L = out[i - 1], R = out[i + 1];
      const gL = L ? x.t - (L.t + L.d) : 9, gR = R ? R.t - (x.t + x.d) : 9;
      const okL = L && gL < 0.04 && Math.abs(L.pf - x.pf) < 1.3, okR = R && gR < 0.04 && Math.abs(R.pf - x.pf) < 1.3;
      if (!okL && !okR) continue;
      const toL = okL && (!okR || L.d >= R.d);
      if (toL) { L.d = x.t + x.d - L.t; } else { R.d = R.t + R.d - x.t; R.t = x.t; }
      out.splice(i, 1); i--;
    }
    // 音から音へ高さをすべらせた途中（ポルタメント）は音にしない：前後の音よりずっと短く（0.4倍未満）、
    // 高さが前後の音のあいだにある音は、次の音（すべり込んだ先）にまとめる
    for (let i = 1; i < out.length - 1; i++) {
      const L = out[i - 1], x = out[i], R = out[i + 1];
      const between = (x.pf - L.pf) * (R.pf - x.pf) > 0 && Math.abs(R.pf - L.pf) >= 1.5;
      const gapR = R.t - (x.t + x.d);
      if (between && x.d < 0.4 * Math.min(L.d, R.d) && x.d < 0.22 && gapR < 0.08) { R.d = R.t + R.d - x.t; R.t = x.t; out.splice(i, 1); i--; }
    }
    // 声のゆれ（ブレ・こぶし）：同じ高さの音のあいだに、すき間なく挟まった短い音（前後の音の0.6倍未満・3.5半音以内）は、
    // 別の音ではなく前後と同じ1つの音のゆれとみなして、1音にまとめる
    for (let i = 1; i < out.length - 1; i++) {
      const L = out[i - 1], x = out[i], R = out[i + 1];
      const tight = x.t - (L.t + L.d) < 0.05 && R.t - (x.t + x.d) < 0.05;
      if (tight && Math.abs(L.pf - R.pf) < 0.7 && Math.abs(x.pf - L.pf) <= 3.5 && x.d < 0.3 && x.d < 0.6 * Math.min(L.d, R.d)) {
        L.pf = (L.pf * L.d + R.pf * R.d) / (L.d + R.d); L.d = R.t + R.d - L.t; out.splice(i, 2); i--;
      }
    }
    // フレーズの歌い出しの「しゃくり」（下や上から音に入る）：前が休みで、次の音よりずっと短く、高さが1半音以上違う音は、次の音にまとめる
    //   短い音が2つ3つ続けて下から上がってくる場合も、まとめて最初のしっかりした音に入れる
    for (let i = 0; i < out.length - 1; i++) {
      const gapL = i ? out[i].t - (out[i - 1].t + out[i - 1].d) : 9;
      if (gapL <= 0.12 || out[i].d >= 0.17) continue;
      let j = i; while (j < out.length - 1 && out[j].d < 0.17 && out[j + 1].t - (out[j].t + out[j].d) < 0.05) j++;
      if (j === i || out[j].d < 0.17) continue;
      const T = out[j], dir = Math.sign(T.pf - out[i].pf);
      let mono = Math.abs(T.pf - out[i].pf) >= 1;
      for (let k = i; k < j; k++) if (Math.sign(out[k + 1].pf - out[k].pf) !== dir) mono = false;
      if (!mono) continue;
      T.d = T.t + T.d - out[i].t; T.t = out[i].t; out.splice(i, j - i);
    }
    /* フレーズの歌い終わりの「落とし」（音を切るときに下へ落ちる）：後ろが休みで、0.2秒未満の短い音が下がりながらすき間なく続くものは、
       その前のしっかりした音の一部とみなす（2026-12-04 ユーザーの直し：ド・シ・ラ# → ド1つ） */
    if (notesFromPitch.falloff !== false) for (let j = out.length - 1; j > 0; j--) {
      const gapR = j < out.length - 1 ? out[j + 1].t - (out[j].t + out[j].d) : 9;
      if (gapR <= 0.12 || out[j].d >= 0.2) continue;
      let i = j; while (i > 0 && out[i].d < 0.2 && out[i].t - (out[i - 1].t + out[i - 1].d) < 0.05 && out[i].pf <= out[i - 1].pf + 0.3) i--;
      if (i === j || out[i].d < 0.17) continue;
      const T = out[i]; if (T.pf - out[j].pf < 0.5) continue;
      T.d = out[j].t + out[j].d - T.t; out.splice(i + 1, j - i); j = i;
    }
    // 同じ高さのまま、ごく短く切れた断片（0.17秒未満・すき間なし・0.6半音以内）は、となりの音の一部とみなす
    for (let i = 0; i < out.length; i++) {
      const x = out[i]; if (x.d >= 0.17) continue;
      const L = out[i - 1], R = out[i + 1];
      const okL = L && x.t - (L.t + L.d) < 0.03 && Math.abs(L.pf - x.pf) < 0.6, okR = R && R.t - (x.t + x.d) < 0.03 && Math.abs(R.pf - x.pf) < 0.6;
      if (okL && (!okR || L.d <= R.d)) { L.d = x.t + x.d - L.t; out.splice(i, 1); i--; }
      else if (okR) { R.d = R.t + R.d - x.t; R.t = x.t; out.splice(i, 1); i--; }
    }
    /* とても短い音（0.09秒未満）で、前後の音にすき間なくくっついているものは、歌い出しの子音（テッ・タッ）や
       音の変わり目で測った高さが一瞬ぶれたもの。となりの長い方の音の一部とみなす（「音が詰まりすぎ」の対策、2026-12-04） */
    if (notesFromPitch.blip !== false) for (let i = 0; i < out.length; i++) {
      const x = out[i]; if (x.d >= (notesFromPitch.blipLen || 0.09) || out.length < 3) continue;
      const L = out[i - 1], R = out[i + 1];
      const okL = L && x.t - (L.t + L.d) < 0.04, okR = R && R.t - (x.t + x.d) < 0.04;
      if (!okL && !okR) continue;
      const toL = okL && (!okR || Math.abs(L.pf - x.pf) <= Math.abs(R.pf - x.pf));
      if (toL) { L.d = x.t + x.d - L.t; } else { R.d = R.t + R.d - x.t; R.t = x.t; }
      out.splice(i, 1); i--;
    }
    // 1オクターブ上（または下）に読んでしまった音を直す：声の倍音を拾うと、ちょうど12半音ずれて読める。
    // 前後3音ずつの真ん中の高さから8半音以上離れていて、12半音ずらすと6半音以内に収まる音は、ずらして読む
    for (let it = 0; it < 2; it++) out.forEach((x, i) => {
      const nb = out.slice(Math.max(0, i - 3), i).concat(out.slice(i + 1, i + 4)).map(y => y.pf);
      if (nb.length < 2) return;
      const med = median(nb), dv = x.pf - med;
      if (Math.abs(dv) < 10) return;                    // 5度・6度の跳躍（ド→ソ、ド→ラ）は本物なので触らない
      const f = x.pf - 12 * Math.round(dv / 12);
      if (Math.abs(f - med) < 5) x.pf = f;
    });
    out.forEach(x => { x.m = Math.round(x.pf); x.raw = x.m; });
    for (let i = 0; i < out.length - 1; i++) {
      const gap = out[i + 1].t - (out[i].t + out[i].d);
      if (gap > 0 && gap < 0.12) out[i].d += gap;
    }
    out.forEach(x => { x.t0 = x.t; x.d0 = x.d; });
    return out;
  }
  function envelope(tr) {
    const { rms, hop, f0, conf } = tr; const rmax = maxOf(rms) || 1e-6;
    return { env: Array.from(rms, v => clamp(v / rmax, 0, 1)), pit: Array.from(f0, (f, i) => conf[i] > 0.7 ? 69 + 12 * Math.log2(f / 440) : 0), hop };
  }

  /* ================= 3. 調の判定（Krumhansl） ================= */
  const MAJ = [6.35, 2.23, 3.48, 2.33, 4.38, 4.09, 2.52, 5.19, 2.39, 3.66, 2.29, 2.88];
  const MIN = [6.33, 2.68, 3.52, 5.38, 2.60, 3.53, 2.54, 4.75, 3.98, 2.69, 3.34, 3.17];
  function corr(a, b) {
    const ma = a.reduce((s, v) => s + v, 0) / 12, mb = b.reduce((s, v) => s + v, 0) / 12;
    let n = 0, da = 0, db = 0;
    for (let i = 0; i < 12; i++) { n += (a[i] - ma) * (b[i] - mb); da += (a[i] - ma) ** 2; db += (b[i] - mb) ** 2; }
    return n / Math.sqrt(da * db + 1e-9);
  }
  /* 「どの7つの音（音階）で歌っているか」を、歌の高さのゆっくりしたずれも許しながら一番よく合うもので選ぶ（2026-12-05）。
     音程が0.5〜1半音ふらつく歌い方でも、ずれを追いかけながら当てはめると、正しい音階が選ばれやすい（採譜ラボの直しで確認）。
     結果：長調の主音（0〜11）。同じ音を使う短調の主音は ＋9 */
  const famCache = new WeakMap(), rankCache = new WeakMap();
  function keyFamily(notes) {
    if (notes.length < 8 || keyFamily.off) return null;
    if (famCache.has(notes)) return famCache.get(notes);
    const cp = notes.map(x => ({ t0: x.t0 ?? x.t, d0: x.d0 ?? x.d, pf0: x.pf0 ?? x.pf }));
    // 短調は「導音」（主音の半音下）も音階に入れて比べる（短調の旋律でよく使うため）。家族は同じ音を使う長調の主音で表す
    const fc = new Array(12).fill(Infinity);
    for (let k = 0; k < 12; k++) for (const mode of ['major', 'minor']) { const c = retune(cp, { tonic: k, mode }, true), f = mode === 'major' ? k : (k + 3) % 12; fc[f] = Math.min(fc[f], c); }
    const rank = fc.map((c, f) => ({ f, c })).sort((a, b) => a.c - b.c);
    famCache.set(notes, rank[0].f); rankCache.set(notes, rank); return rank[0].f;
  }
  /* 調の候補（耳で選んでもらう用）：音階の当てはまりが良い順に n 個。それぞれ長調か短調かも選んで返す */
  function keyCandidates(notes, n = 3) {
    keyFamily(notes); const rank = rankCache.get(notes);
    if (!rank) { const k = detectKey(notes); return [k]; }
    return rank.slice(0, n).map(r => { const k = detectKey(notes, null, r.f); return { tonic: k.tonic, mode: k.mode, cost: r.c }; });
  }
  function detectKey(notes, onlyMode = null, famForce = null) {     // onlyMode：長調だけ／短調だけで一番合う調を探す。famForce：音階の仲間を決めて選ぶ
    const fam = famForce ?? keyFamily(notes);
    /* 歌い手の全体の基準の高さ（ピアノの音からのずれ）も一緒に探す（2026-12-05）。
       全体に0.4半音低く歌う人だと、そのまま数えると半音下の調に読んでしまうため。−0.45〜＋0.45半音を試し、調が一番よく合うずれを選ぶ */
    const offs = detectKey.noOffset ? [0] : [-0.45, -0.4, -0.35, -0.3, -0.25, -0.2, -0.15, -0.1, -0.05, 0, 0.05, 0.1, 0.15, 0.2, 0.25, 0.3, 0.35, 0.4, 0.45];
    let best = { s: -9 };
    for (const g of offs) {
      // 音名の分布：半音の境目あたりで歌った音（例：ドとシのあいだ）は、両方の音名に分けて数える
      const h = new Array(12).fill(0);
      notes.forEach(x => {
        const v = (x.pf !== undefined ? x.pf : x.m) - g, lo = Math.floor(v), f = v - lo, w = x.d * (0.5 + x.amp);
        const wHi = clamp((f - 0.25) / 0.5, 0, 1);              // 端数0.25未満は下の音、0.75以上は上の音、その間は按分
        h[pcOf(lo)] += w * (1 - wHi); h[pcOf(lo + 1)] += w * wHi;
      });
      // 歌い出しと歌い終わりの音は、主音であることが多い
      if (notes.length) { const L = notes[notes.length - 1], F = notes[0]; h[pcOf(Math.round((L.pf ?? L.m) - g))] += 0.6; h[pcOf(Math.round((F.pf ?? F.m) - g))] += 0.3; }
      for (let k = 0; k < 12; k++) for (const [mode, prof] of [['major', MAJ], ['minor', MIN]]) {
        if (onlyMode && mode !== onlyMode) continue;
        if (fam !== null && k !== (mode === 'major' ? fam : (fam + 9) % 12)) continue;   // 音階の仲間の中で、長調か短調かを選ぶ
        // Krumhansl の調の型との相関 ＋ 調の音に入る割合（短いメロディでは相関だけだと、主音の近い別の調と取り違えやすい）
        const sc = (mode === 'major' ? [0, 2, 4, 5, 7, 9, 11] : [0, 2, 3, 5, 7, 8, 10, 11]).map(i => (i + k) % 12);
        const tot = h.reduce((a, b) => a + b, 0) || 1, inS = sc.reduce((a, pc) => a + h[pc], 0) / tot;
        const s = corr(h, prof.map((_, i) => prof[(i - k + 12) % 12])) + 2 * inS - (detectKey.offPen ?? 0.6) * g * g;
        if (s > best.s) best = { s, tonic: k, mode, off: g };
      }
    }
    return best;
  }
  const scaleOf = key => (key.mode === 'major' ? [0, 2, 4, 5, 7, 9, 11] : [0, 2, 3, 5, 7, 8, 10]).map(i => (i + key.tonic) % 12);

  /* ================= 4. 音痴補正 ================= */
  function correct(notes, key, amount) {
    notes.forEach(x => { x.m = x.raw; x.fixed = false; });
    if (amount <= 0.001 || !notes.length) return;
    const sc = scaleOf(key); if (key.mode === 'minor') sc.push((key.tonic + 11) % 12);
    // 候補：歌った高さに近い3つ（丸めた音と、その上下）。強さが上がるほど「調の外の音」を嫌う
    // 前の音との音程（歌った音程に近いほど良い）も合わせて、全体で一番自然な並びを選ぶ
    const outPen = 0.3 + 3 * amount;
    const C = notes.map(x => [x.raw - 1, x.raw, x.raw + 1]);
    // 調の中での音の安定度（主音・5度・3度ほど安定）。長い音・フレーズの始めと終わりの音ほど、安定した音になりやすい
    const prof = key.mode === 'major' ? MAJ : MIN, pmax = Math.max(...prof);
    const ph0 = phrases(notes), edge = new Set(); ph0.forEach(p => { edge.add(p[0]); edge.add(p[p.length - 1]); });
    const local = (x, c) => {
      const steady = x.d > 0.45 && Math.abs(x.pf - x.raw) < 0.25;          // 長く安定して歌った音は「わざと」
      let v = (x.pf - c) ** 2 * (steady ? 3 : 1.4);
      if (!sc.includes(pcOf(c))) v += outPen * (steady ? 0.4 : x.d > 0.3 ? 0.7 : 1);
      const wTon = (edge.has(x) ? 0.5 : 0) + Math.min(0.5, x.d);
      v += amount * wTon * 0.9 * (1 - prof[pcOf(c - key.tonic)] / pmax);
      return v;
    };
    const n = notes.length, cost = [], back = [];
    cost[0] = C[0].map(c => local(notes[0], c)); back[0] = [0, 0, 0];
    for (let i = 1; i < n; i++) {
      cost[i] = []; back[i] = [];
      const sung = notes[i].pf - notes[i - 1].pf;
      C[i].forEach((c, k) => {
        let best = Infinity, bj = 0;
        C[i - 1].forEach((p, j) => { const v = cost[i - 1][j] + 0.6 * Math.abs((c - p) - sung) ** 1.5 * Math.min(1, amount * 1.5); if (v < best) { best = v; bj = j; } });
        cost[i][k] = best + local(notes[i], c); back[i][k] = bj;
      });
    }
    let k = cost[n - 1].indexOf(Math.min(...cost[n - 1]));
    for (let i = n - 1; i >= 0; i--) { const c = C[i][k]; if (c !== notes[i].raw) { notes[i].m = c; notes[i].fixed = true; } k = back[i][k]; }
    // 音階の駆け上がり・駆け下り：同じ向きに小さく動く短い音の並びは、人の耳と同じく「音階を1つずつ」と聞き取る。
    // 速い動きの途中の音は、上手な人でも音と音のあいだの高さで歌われやすい（両端と並びの形から、本来の音を決める）
    if (amount >= 0.3) {
      const deg = m => { const o = Math.floor((m - key.tonic) / 12); const pc = pcOf(m - key.tonic); let k = SCI.findIndex(v => v === pc); return k < 0 ? null : o * SCI.length + k; };
      const SCI = sc.map(p => pcOf(p - key.tonic)).sort((a, b) => a - b);
      const fromDeg = d => { const o = Math.floor(d / SCI.length), k = ((d % SCI.length) + SCI.length) % SCI.length; return key.tonic + o * 12 + SCI[k]; };
      let i = 0;
      while (i < n - 1) {
        const dir = Math.sign(notes[i + 1].pf - notes[i].pf); let j = i;
        while (j < n - 1 && Math.sign(notes[j + 1].pf - notes[j].pf) === dir && Math.abs(notes[j + 1].pf - notes[j].pf) <= 3.5 && Math.abs(notes[j + 1].pf - notes[j].pf) >= 0.6 && notes[j + 1].t - (notes[j].t + notes[j].d) < 0.12) j++;
        const L = j - i + 1;
        if (dir !== 0 && L >= 3) {
          // 始まりの音（補正後）から、音階を1つずつ進めた並びと、歌った高さの並びを比べる。始まりを1つ上下にずらした候補も試す
          let best = null;
          for (const s0 of [notes[i].m, notes[i].m - 1, notes[i].m + 1, notes[i].m - 2, notes[i].m + 2]) {
            const d0 = deg(s0); if (d0 === null) continue;
            const seq = []; for (let k = 0; k < L; k++) seq.push(fromDeg(d0 + dir * k));
            let err = 0, worst = 0; for (let k = 0; k < L; k++) { const e = Math.abs((notes[i + k].pf) - seq[k]); err += e; worst = Math.max(worst, e); }
            if (worst > 1.5) continue;            // 1音でも大きく離れる並びは採らない
            if (!best || err < best.err) best = { err, seq };
          }
          if (best && best.err / L < 1.0) for (let k = 0; k < L; k++) if (notes[i + k].m !== best.seq[k]) { notes[i + k].m = best.seq[k]; notes[i + k].fixed = true; }
        }
        i = Math.max(j, i + 1);
      }
    }
    // 跳びすぎた音（前後から7半音以上離れ、すぐ戻る短い音）は、1オクターブ動かした方が自然かを見る
    if (amount > 0.6) for (let i = 1; i < n - 1; i++) {
      const x = notes[i], a = notes[i - 1].m, c = notes[i + 1].m;
      if (Math.abs(x.m - a) > 7 && Math.abs(x.m - c) > 7 && Math.abs(a - c) <= 7 && x.d < 0.35) { x.m += x.m > a ? -12 : 12; x.fixed = true; }
    }
    // 歌い終わり：最後の音が主音の半音となりなら、主音に着地させる
    const last = notes[n - 1], tonicNear = [last.m - 1, last.m + 1].find(c => pcOf(c) === key.tonic);
    if (amount > 0.3 && pcOf(last.m) !== key.tonic && tonicNear !== undefined && Math.abs(last.pf - tonicNear) < 1.3) { last.m = tonicNear; last.fixed = true; }
  }

  // 繰り返しの旋律は、2回分の歌を合わせて高さを決める（片方の歌いそこねを、もう片方で補う）
  function unifyRepeats(notes, nt, amount) {
    if (amount < 0.2 || !nt) return;
    // (1) フレーズ単位：音程の動きがよく似た同じ長さのフレーズどうしは、同じ番目の音の高さを平均して決める
    //    （例：きらきら星の1番目と最後のフレーズ。歌い出しで低めに入った音を、もう1回の歌で補う）
    { const ph = phrases(notes);
      for (let a = 0; a < ph.length; a++) for (let b = a + 1; b < ph.length; b++) {
        const A = ph[a], B = ph[b]; if (Math.abs(A.length - B.length) > 2 || Math.min(A.length, B.length) < 4) continue;
        if (similarity(A, B) < 0.6) continue;
        // 音の並びを、抜け・余分を許して対応させる（高さの差で比べる）
        const n1 = A.length, n2 = B.length, D = [...Array(n1 + 1)].map(() => new Float32Array(n2 + 1)), P = [...Array(n1 + 1)].map(() => new Int8Array(n2 + 1));
        for (let i = 1; i <= n1; i++) { D[i][0] = i; P[i][0] = 1; } for (let j = 1; j <= n2; j++) { D[0][j] = j; P[0][j] = 2; }
        const sh = median(B.map(y => y.pf)) - median(A.map(x => x.pf)), o0 = 12 * Math.round(sh / 12);
        for (let i = 1; i <= n1; i++) for (let j = 1; j <= n2; j++) {
          const c = Math.min(2, Math.abs(B[j - 1].pf - o0 - A[i - 1].pf)), m = D[i - 1][j - 1] + c, u = D[i - 1][j] + 1, l = D[i][j - 1] + 1;
          if (m <= u && m <= l) { D[i][j] = m; P[i][j] = 0; } else if (u <= l) { D[i][j] = u; P[i][j] = 1; } else { D[i][j] = l; P[i][j] = 2; }
        }
        if (D[n1][n2] / Math.max(n1, n2) > 0.7) continue;      // 高さの並びまで似ているときだけ
        const pairs = []; { let i = n1, j = n2; while (i > 0 && j > 0) { const p = P[i][j]; if (p === 0) { pairs.push([A[i - 1], B[j - 1]]); i--; j--; } else if (p === 1) i--; else j--; } }
        pairs.forEach(([x, y]) => { const o = 12 * Math.round((y.pf - x.pf) / 12);
          if (Math.abs(y.pf - o - x.pf) > 1.2) return;
          const avg = (x.pf * x.d + (y.pf - o) * y.d) / (x.d + y.d);
          const rx = Math.round(avg), ry = rx + o;
          x.pf = avg; y.pf = avg + o;                               // 2回分を合わせた高さで、あとの補正も判断する
          if (rx !== x.raw) { x.raw = rx; x.unified = true; } if (ry !== y.raw) { y.raw = ry; y.unified = true; } });
      } }
    // (2) 2小節ブロック単位（構成の読み取りで同じ記号になった所）
    const ph = phrases(notes); const st = structure(notes, nt, ph);
    const UB = st.UB, groups = {};
    st.secs.forEach(sc => { if (sc.kind === 'rep') sc.units.forEach((u, k) => { (groups[sc.letter + ':' + k] = groups[sc.letter + ':' + k] || []).push(u); }); });
    Object.values(groups).forEach(us => {
      if (us.length < 2) return;
      // ブロックの中で同じ位置（±1/4拍）にある音どうしを対応させる
      const byPos = {};
      notes.forEach((x, i) => { const b = nt.beats[i].s, u = Math.floor(b / UB); if (!us.includes(u)) return; const key = Math.round((b - u * UB) * 4); (byPos[key] = byPos[key] || []).push(x); });
      Object.values(byPos).forEach(xs => {
        if (xs.length < 2) return;
        const base = xs.reduce((a, x) => x.d > a.d ? x : a, xs[0]);
        const mates = xs.filter(x => Math.abs(x.pf - base.pf) < 1.5 || Math.abs(x.pf - 12 - base.pf) < 1.5 || Math.abs(x.pf + 12 - base.pf) < 1.5);
        if (mates.length < 2) return;
        const avg = mates.reduce((a, x) => a + (x.pf - 12 * Math.round((x.pf - base.pf) / 12)) * x.d, 0) / mates.reduce((a, x) => a + x.d, 0);
        mates.forEach(x => { const o = 12 * Math.round((x.pf - base.pf) / 12); const r = Math.round(avg) + o; if (r !== x.raw) { x.raw = r; x.unified = true; } });
      });
    });
  }

  // 補正（0〜1）：音程は調の音へ、リズムは拍の格子へ、強さに応じて寄せる
  /* 調を手がかりに、歌の高さのゆっくりしたずれを追いかける。ずれの量（−1.5〜＋1.5半音）を音ごとに少しずつしか変わらないものとして、
     「前後4秒の音が調の音に一番よく乗るずれ」を、全体でなめらかにつながるように選ぶ（動的計画法）。
     半音の格子からの端数だけを見る方法では、半音以上ずれていく歌（伴奏なしでは誰でも起きる）を追えないため */
  function retune(notes, key, costOnly = false) {
    if (notes.length < 8 || (retune.off && !costOnly)) return null;
    const sc = scaleOf(key); if (key.mode === 'minor') sc.push((key.tonic + 11) % 12);
    const dist = v => { let b = 9; for (let k = Math.floor(v) - 1; k <= Math.floor(v) + 2; k++) if (sc.includes(pcOf(k))) b = Math.min(b, Math.abs(v - k)); return b; };
    const D = []; for (let d = -1.5; d <= 1.5001; d += 0.05) D.push(+d.toFixed(2));
    const RT = { lam: 12, w: 8, pr: 0.15 };
    const n = notes.length, cost = [], back = [];
    const near = notes.map(x => notes.filter(y => Math.abs(y.t0 - x.t0) <= 4));
    const em = (i, d) => { let s1 = 0, w = 0; near[i].forEach(y => { const dt = Math.abs(y.t0 - notes[i].t0); if (dt > 4) return; const ww = y.d0 * Math.exp(-dt / 3); s1 += ww * Math.min(0.5, dist(y.pf0 - d)) ** 2; w += ww; }); return s1 / w * RT.w + RT.pr * d * d; };
    cost[0] = D.map(d => em(0, d)); back[0] = D.map(() => -1);
    for (let i = 1; i < n; i++) {
      const dt = Math.max(0.1, notes[i].t0 - notes[i - 1].t0), lam = RT.lam / dt;
      cost[i] = []; back[i] = [];
      D.forEach((d, k) => { let b = Infinity, bj = 0; D.forEach((p, j) => { const v = cost[i - 1][j] + lam * (d - p) ** 2; if (v < b) { b = v; bj = j; } }); cost[i][k] = b + em(i, d); back[i][k] = bj; });
    }
    if (costOnly) return Math.min(...cost[n - 1]);
    let k = cost[n - 1].indexOf(Math.min(...cost[n - 1]));
    for (let i = n - 1; i >= 0; i--) { const d = D[k]; notes[i].pf = notes[i].pf0 - d; notes[i].raw = Math.round(notes[i].pf); notes[i].drift = d; k = back[i][k]; }
  }
  function applyCorrection(notes, key, amount, drumOn = null, opts = {}) {
    notes.forEach(x => { x.t = x.t0; x.d = x.d0; if (x.raw0 === undefined) x.raw0 = x.raw; x.raw = x.raw0; if (x.pf0 === undefined) x.pf0 = x.pf; x.pf = x.pf0; });
    if (amount > 0.2) retune(notes, key);
    let nt = notate(notes, drumOn, opts);
    unifyRepeats(notes, nt, amount);
    correct(notes, key, amount);
    const r = Math.pow(clamp(amount, 0, 1), 0.85);
    if (r > 0) {
      notes.forEach((x, i) => {
        const tq = nt.timeOf(nt.beats[i].s), eq = nt.timeOf(nt.beats[i].e);
        x.t = x.t0 + r * (tq - x.t0);
        const e = (x.t0 + x.d0) + r * (eq - (x.t0 + x.d0));
        x.d = Math.max(0.06, e - x.t);
      });
      for (let i = 0; i < notes.length - 1; i++) if (notes[i].t + notes[i].d > notes[i + 1].t) notes[i].d = Math.max(0.05, notes[i + 1].t - notes[i].t);
    }
    return nt;
  }

  /* ================= 5. フレーズ・場面・繰り返し ================= */
  function phrases(notes) {
    const ph = []; let cur = [];
    notes.forEach(x => {
      if (cur.length) {
        const prev = cur[cur.length - 1], gap = x.t - (prev.t + prev.d), len = x.t - cur[0].t;
        if (gap > 0.28 || (len > 7 && prev.d > 0.4)) { ph.push(cur); cur = []; }
      }
      cur.push(x);
    });
    if (cur.length) ph.push(cur);
    return ph;
  }
  // フレーズの形が似ているかを測る（0〜1）：音程の動き（移調しても同じ）と、音の長さの比を、ずれを許して並べて比べる
  function similarity(a, b, maxN = 12) {
    const feat = p => p.slice(0, maxN).map((x, i, arr) => i ? { iv: x.m - arr[i - 1].m, r: Math.log2(Math.max(0.08, x.d) / Math.max(0.08, arr[i - 1].d)) } : null).slice(1);
    const A = feat(a), B = feat(b);
    if (A.length < 2 || B.length < 2) return 0;
    const n = A.length, m = B.length, D = [...Array(n + 1)].map(() => new Float32Array(m + 1));
    for (let i = 1; i <= n; i++) D[i][0] = i * 0.8;
    for (let j = 1; j <= m; j++) D[0][j] = j * 0.8;
    for (let i = 1; i <= n; i++) for (let j = 1; j <= m; j++) {
      const c = Math.min(1, Math.abs(A[i - 1].iv - B[j - 1].iv) / 3) * 0.75 + Math.min(1, Math.abs(A[i - 1].r - B[j - 1].r)) * 0.25;
      D[i][j] = Math.min(D[i - 1][j - 1] + c, D[i - 1][j] + 0.8, D[i][j - 1] + 0.8);
    }
    return clamp(1 - D[n][m] / Math.max(n, m), 0, 1);
  }
  /* 曲の構成を読む（2小節ずつの「ブロック」で比べる。フレーズの切れ目は鼻歌だとずれやすいため）
     ・ブロックごとに、8分音符の位置ごとの音名（オクターブ違いは同じ扱い）を並べ、前後1つのずれを許して比べる
     ・似たブロックに同じ記号。2回以上出る記号＝繰り返しの旋律。1回きりのブロックが続く所は1つの「展開」部分
     ・歌っていないブロック・フレーズ間の長い間＝間奏 */
  function structure(notes, nt, ph) {
    const UB = 2 * (nt.bpb || 4), SL = UB * 2;
    const last = Math.max(...nt.beats.map(b => b.e)), nU = Math.max(1, Math.ceil(last / UB));
    const U = [...Array(nU)].map(() => [...Array(SL)].map(() => new Float32Array(12)));
    notes.forEach((n, i) => {
      const s0 = nt.beats[i].s, e0 = Math.max(nt.beats[i].e, s0 + 0.5);
      for (let q = Math.floor(s0 * 2); q < Math.ceil(e0 * 2); q++) { const u = Math.floor(q / SL); if (u >= 0 && u < nU) U[u][q % SL][pcOf(n.m)] += 1; }
    });
    const fill = U.map(u => u.filter(v => v.some(a => a > 0)).length / SL);
    const cos = (A, B) => { let d = 0, na = 0, nb = 0; for (let p = 0; p < 12; p++) { d += A[p] * B[p]; na += A[p] * A[p]; nb += B[p] * B[p]; } return na && nb ? d / Math.sqrt(na * nb) : (!na && !nb ? 1 : 0); };
    const one = (a, b) => { let s1 = 0; for (let k = 0; k < SL; k++) { let best = 0; for (const d of [-1, 0, 1]) { const kk = k + d; if (kk >= 0 && kk < SL) best = Math.max(best, cos(U[a][k], U[b][kk]) * (d ? 0.85 : 1)); } s1 += best; } return s1 / SL; };
    const sim = (a, b) => (one(a, b) + one(b, a)) / 2;
    const empty = u => fill[u] < 0.25;
    // 記号を付ける
    const letter = new Array(nU).fill(-1); let nl = 0;
    for (let u = 0; u < nU; u++) {
      if (empty(u)) continue;
      let best = -1, bs = 0;
      for (let v = 0; v < u; v++) if (!empty(v)) { const x = sim(u, v); if (x > bs) { bs = x; best = v; } }
      letter[u] = best >= 0 && bs >= 0.62 ? letter[best] : nl++;
    }
    const count = {}; letter.forEach(L => { if (L >= 0) count[L] = (count[L] || 0) + 1; });
    const rep = u => letter[u] >= 0 && count[letter[u]] >= 2;
    // 部分（セクション）にまとめる：同じ記号の続き／1回きりのブロックの続き／間奏
    const secs = [];
    for (let u = 0; u < nU; u++) {
      const kind = empty(u) ? 'gap' : rep(u) ? 'rep' : 'dev';
      const key = kind === 'rep' ? 'L' + letter[u] : kind;
      const cur = secs[secs.length - 1];
      if (cur && cur.key === key && (kind !== 'rep' || cur.units[cur.units.length - 1] === u - 1)) cur.units.push(u);
      else secs.push({ key, kind, units: [u], letter: kind === 'rep' ? letter[u] : -1 });
    }
    // 前後の端の「間」は間奏にしない（前奏・後奏は別に作る）
    while (secs.length > 1 && secs[secs.length - 1].kind === 'gap') secs.pop();
    // 最後の、ほとんど歌っていない短いブロックは、前の部分の続き（歌い終わりの余韻）
    if (secs.length > 1) { const L = secs[secs.length - 1]; if (L.units.length === 1 && fill[L.units[0]] < 0.5) { secs.pop(); secs[secs.length - 1].units.push(L.units[0]); } }
    // 音の高さ（サビ判定用）
    const pitchOfUnits = us => { let a = 0, w = 0; notes.forEach((n, i) => { const u = Math.floor(nt.beats[i].s / UB); if (us.includes(u)) { a += n.m * n.d; w += n.d; } }); return w ? a / w : 0; };
    secs.forEach(sc => { sc.pitch = pitchOfUnits(sc.units); });
    // サビ：繰り返される記号のうち、高く・多く・後に出るもの。最初に出る記号は「テーマ（Aメロ）」として扱う
    const firstLetter = (secs.find(x => x.kind !== 'gap') || {}).letter;
    const repLetters = [...new Set(secs.filter(x => x.kind === 'rep').map(x => x.letter))];
    const meanP = notes.reduce((a, n) => a + n.m, 0) / notes.length;
    let chorus = -1, cs = -1e9;
    repLetters.forEach(L => {
      if (L === firstLetter && repLetters.length > 1) return;
      const ss = secs.filter(x => x.letter === L);
      const sc = (ss.reduce((a, x) => a + x.pitch, 0) / ss.length - meanP) * 0.5 + ss.length + secs.indexOf(ss[0]) / secs.length * 2;
      if (sc > cs) { cs = sc; chorus = L; }
    });
    if (chorus === firstLetter && secs.filter(x => x.letter === chorus).length < 3) chorus = -1;   // 冒頭の旋律が戻るだけなら「再現」
    // 名前
    const names = {}; let k = 0; const occ = {};
    secs.forEach(sc => {
      if (sc.kind === 'gap') { sc.label = '間奏'; return; }
      const id = sc.kind === 'rep' ? 'L' + sc.letter : 'dev' + secs.indexOf(sc);
      if (sc.kind === 'rep' && sc.letter === chorus) sc.label = 'サビ';
      else { if (names[id] === undefined) names[id] = 'ABCDEFG'[k++] || '?'; sc.label = names[id]; }
      occ[id] = (occ[id] || 0) + 1; sc.occ = occ[id];
      if (sc.occ > 1 && sc.label !== 'サビ') sc.label += '（再現）';
      sc.isChorus = sc.letter === chorus && chorus >= 0;
      sc.isTheme = sc.kind === 'rep' && sc.letter === firstLetter;
      sc.total = secs.filter(x => x.key === sc.key).length;
    });
    secs.forEach(sc => { sc.b0 = sc.units[0] * UB; sc.b1 = (sc.units[sc.units.length - 1] + 1) * UB; sc.t0 = nt.timeOf(sc.b0); sc.t1 = nt.timeOf(sc.b1); });
    const secOfBeat = b => { let r = 0; secs.forEach((sc, i) => { if (b >= sc.b0 - 0.5) r = i; }); return r; };
    const phraseSec = ph.map(p => secOfBeat(nt.beats[notes.indexOf(p[0])].s));
    const anyRepeat = repLetters.length > 0;
    return { secs, phraseSec, chorus, anyRepeat, UB };
  }

  /* ================= 6. 和音付け（MySong 方式＋映画音楽の語彙） ================= */
  // [名前, 根音(主音からの半音), 構成音, 色の音(7th等。和音の響き用), 種類]
  const VOCAB = {
    major: [
      ['I', 0, [0, 4, 7], [11, 2], 'T'], ['ii', 2, [2, 5, 9], [0], 'S'], ['iii', 4, [4, 7, 11], [2], 'T'], ['IV', 5, [5, 9, 0], [4, 7], 'S'],
      ['V', 7, [7, 11, 2], [5], 'D'], ['vi', 9, [9, 0, 4], [7], 'T'], ['V/V', 2, [2, 6, 9], [0], 'D'], ['iv', 5, [5, 8, 0], [], 'S'],
      ['bVI', 8, [8, 0, 3], [7], 'S'], ['bVII', 10, [10, 2, 5], [9], 'D'], ['bIII', 3, [3, 7, 10], [2], 'T'], ['III', 4, [4, 8, 11], [2], 'D'],
      ['Isus', 0, [0, 5, 7], [2], 'T']],
    minor: [
      ['i', 0, [0, 3, 7], [2, 10], 'T'], ['iv', 5, [5, 8, 0], [3], 'S'], ['V', 7, [7, 11, 2], [5], 'D'], ['v', 7, [7, 10, 2], [5], 'D'],
      ['VI', 8, [8, 0, 3], [7], 'S'], ['III', 3, [3, 7, 10], [2], 'T'], ['VII', 10, [10, 2, 5], [8], 'D'], ['IV', 5, [5, 9, 0], [3], 'S'],
      ['bII', 1, [1, 5, 8], [0], 'S'], ['ii°', 2, [2, 5, 8], [0], 'S'], ['isus', 0, [0, 5, 7], [2], 'T'], ['V/III', 10, [10, 2, 5], [8], 'D']]
  };
  // 和音の流れの点数（対数）。古典の機能和声＋映画音楽でよく聴く流れ
  const FLOW = {
    major: {
      'I>IV': 1.2, 'I>V': 1.0, 'I>vi': 1.1, 'I>ii': .6, 'I>iii': .5, 'I>bVI': .9, 'I>bVII': .7, 'I>iv': .7, 'I>III': .5, 'I>Isus': .5,
      'ii>V': 1.3, 'ii>IV': .4, 'iii>vi': .9, 'iii>IV': .8, 'IV>V': 1.2, 'IV>I': 1.0, 'IV>iv': .9, 'IV>ii': .5, 'IV>vi': .6, 'IV>bVII': .6,
      'V>I': 1.5, 'V>vi': .9, 'V>IV': .4, 'vi>IV': 1.2, 'vi>ii': .9, 'vi>V': .8, 'vi>iii': .5, 'V/V>V': 1.3, 'iv>I': 1.1, 'iv>V': .7,
      'bVI>bVII': 1.3, 'bVII>I': 1.3, 'bVI>IV': .8, 'bVI>I': .7, 'bIII>bVI': .8, 'bIII>IV': .7, 'III>vi': 1.1, 'Isus>I': 1.0, 'I>V/V': .5
    },
    minor: {
      'i>iv': 1.1, 'i>VI': 1.2, 'i>V': 1.0, 'i>VII': .8, 'i>III': .7, 'i>IV': .8, 'i>bII': .4, 'i>v': .6, 'i>isus': .4,
      'iv>V': 1.3, 'iv>i': .8, 'iv>VII': .8, 'iv>bII': .7, 'V>i': 1.6, 'V>VI': .9, 'v>VI': .8, 'v>iv': .6,
      'VI>VII': 1.3, 'VI>III': .9, 'VI>iv': .8, 'VI>V': .9, 'VI>i': .7, 'VII>III': 1.1, 'VII>i': 1.1, 'III>VII': .8, 'III>VI': .9,
      'III>iv': .7, 'IV>i': .7, 'IV>V': .8, 'bII>V': 1.3, 'ii°>V': 1.3, 'isus>i': 1.0, 'V/III>III': 1.2, 'VII>VI': .5
    }
  };
  function harmonize(notes, key, opts = {}) {
    const ph = phrases(notes);
    // 和音を変える区間：拍子が分かっていれば小節ごと（速い曲は2小節ごと）。分からなければフレーズの頭と1.3〜2.6秒ごと
    const spans = [];
    const nt = opts.nt;
    if (nt) {
      const B = nt.bpb || 4, barSec = B * nt.T0, per = barSec < 0.9 ? 2 : 1;
      const phOfNote = new Map(); ph.forEach((p, pi) => p.forEach(x => phOfNote.set(x, pi)));
      let cur = null, curKey = null;
      notes.forEach((x, i) => {
        const bar = Math.floor(nt.beats[i].s / (B * per) + 1e-6);
        const pi = phOfNote.get(x);
        // 新しい小節、または新しいフレーズの頭で区切る
        if (!cur || bar !== curKey || (pi !== cur.phrase && x === ph[pi][0])) { cur = { notes: [], phrase: pi }; spans.push(cur); curKey = bar; }
        cur.notes.push(x);
      });
    } else ph.forEach((p, pi) => {
      let st = 0;
      for (let i = 0; i < p.length; i++) {
        const len = p[i].t - p[st].t;
        if (i > st && ((len > 1.3 && p[i].d > 0.32) || len > 2.6)) { spans.push({ notes: p.slice(st, i), phrase: pi }); st = i; }
      }
      spans.push({ notes: p.slice(st), phrase: pi });
    });
    const V = VOCAB[key.mode], F = FLOW[key.mode];
    const sc = scaleOf({ tonic: 0, mode: key.mode });
    // 各和音の「音の出やすさ」の分布：和音の音は高く、調の音は中くらい、調の外の音は低く
    const mu = V.map(c => {
      const w = new Array(12).fill(0);
      for (let p = 0; p < 12; p++) w[p] = c[2].includes(p) ? (p === c[2][0] ? 0.24 : 0.19) : c[3].includes(p) ? 0.07 : sc.includes(p) ? 0.035 : 0.01;
      const s = w.reduce((a, b) => a + b, 0); return w.map(v => Math.log(v / s));
    });
    const hist = spans.map(s => {
      const h = new Array(12).fill(0);
      s.notes.forEach((x, j) => {
        const onBeat = nt ? Math.abs(nt.beats[notes.indexOf(x)].s % 1) < 0.01 : false;
        h[pcOf(x.m - key.tonic)] += x.d * (j === 0 ? 1.7 : 1) * (onBeat ? 1.3 : 0.8) * (0.6 + x.amp) * (x.d > 0.4 ? 1.3 : 1);
      });
      return h;
    });
    // 同じ旋律の2回目は、前と違う和音を少しだけ優遇する（繰り返しで豪華に）
    const repeatOf = ph.map((p, i) => { for (let j = 0; j < i; j++) if (similarity(ph[j], p) > 0.62) return j; return -1; });
    const alpha = opts.alpha ?? 0.62;              // 旋律への合わせ具合（MySong の jazz factor）
    const n = spans.length, K = V.length;
    const obs = (i, k) => { let s = 0; for (let p = 0; p < 12; p++) s += hist[i][p] * mu[k][p]; return s; };
    const flow = (a, b, i) => {
      const key2 = V[a][0] + '>' + V[b][0];
      let v = F[key2] ?? (a === b ? 0.1 : -0.6);
      if (a === b && spans[i].phrase !== spans[i - 1].phrase) v -= 0.5;
      return v;
    };
    const score = Array.from({ length: n }, () => new Float64Array(K).fill(-1e18)), back = Array.from({ length: n }, () => new Int16Array(K));
    for (let k = 0; k < K; k++) score[0][k] = alpha * obs(0, k) + (1 - alpha) * (V[k][4] === 'T' && V[k][1] === 0 ? 2.2 : V[k][4] === 'T' ? 0.5 : -0.5);
    const firstChoice = {};
    for (let i = 1; i < n; i++) for (let k = 0; k < K; k++) {
      let o = alpha * obs(i, k);
      // 終わりの直前は属和音（V）か下属和音に向かいやすく
      if (i === n - 2 && ['D', 'S'].includes(V[k][4])) o += 0.8;
      for (let j = 0; j < K; j++) {
        const v = score[i - 1][j] + o + (1 - alpha) * 2.2 * flow(j, k, i);
        if (v > score[i][k]) { score[i][k] = v; back[i][k] = j; }
      }
    }
    let k = 0, bv = -1e18;
    for (let j = 0; j < K; j++) { const v = score[n - 1][j] + (V[j][1] === 0 && V[j][2][0] === 0 && !V[j][0].includes('sus') ? 3 : -1); if (v > bv) { bv = v; k = j; } }
    for (let i = n - 1; i >= 0; i--) { const c = V[k]; spans[i].chord = mk(c, key); spans[i].t = spans[i].notes[0].t; k = back[i][k]; }
    // 繰り返しのフレーズは、1回目と同じ和音が続く所に「色の音」を足して豪華にする
    spans.forEach(s => {
      const r = repeatOf[s.phrase];
      s.repeat = r >= 0;
      if (s.repeat) s.chord.rich = true;
    });
    spans.forEach((s, i) => { s.end = i < n - 1 ? spans[i + 1].t : s.notes[s.notes.length - 1].t + s.notes[s.notes.length - 1].d; });
    return { spans, phrases: ph, repeatOf };
  }
  function mk(c, key) {
    return { name: c[0], root: (c[1] + key.tonic) % 12, tones: c[2].map(t => (t + key.tonic) % 12), color: c[3].map(t => (t + key.tonic) % 12), fn: c[4] };
  }
  function chordLabel(c, key) {
    const flat = [1, 3, 5, 8, 10].includes(key.tonic) || (key.mode === 'minor' && [0, 2, 5, 7].includes(key.tonic));
    const nm = (flat ? NAMES_F : NAMES_S)[c.root];
    const has = i => c.tones.includes((c.root + i) % 12);
    if (has(5) && !has(3) && !has(4)) return nm + 'sus4';
    const minor = has(3) && !has(4), dim = minor && has(6);
    return nm + (dim ? 'dim' : minor ? 'm' : '') + (c.rich && c.color.length ? (c.color.includes((c.root + 11) % 12) ? 'maj7' : c.color.includes((c.root + 10) % 12) ? '7' : c.color.includes((c.root + 2) % 12) ? 'add9' : '') : '');
  }

  /* ================= 7. 声部進行（なめらかな和音のつなぎ・低音の線） ================= */
  function bestVoicing(pcs, lo, hi, prev, topLimit, nv = 4) {
    const avail = []; for (let m = lo; m <= Math.min(hi, topLimit); m++) if (pcs.includes(m % 12)) avail.push(m);
    let best = null, bs = Infinity;
    const pick = (start, acc) => {
      if (acc.length === nv) {
        const set = new Set(acc.map(m => m % 12));
        if (!set.has(pcs[0]) || !set.has(pcs[1])) return;
        for (let i = 1; i < acc.length; i++) if (acc[i] - acc[i - 1] > 9) return;
        let c = 0;
        if (prev) for (let i = 0; i < nv; i++) c += Math.abs(acc[i] - prev[Math.min(i, prev.length - 1)]);
        else c = Math.abs(acc.reduce((a, b) => a + b, 0) / nv - (lo + hi) / 2);
        c += (nv - set.size) * 2;                       // 同じ音の重複は少なめに
        if (c < bs) { bs = c; best = [...acc]; }
        return;
      }
      for (let i = start; i < avail.length; i++) pick(i + 1, [...acc, avail[i]]);
    };
    pick(0, []);
    return best || avail.slice(0, nv);
  }
  function bassLine(spans, pedalUntil) {
    let prev = null; const out = [];
    spans.forEach((s, i) => {
      const c = s.chord;
      const cands = [];
      for (const pc of [c.root, c.tones[1], c.tones[2]]) for (let m = 28; m <= 43; m++) if (m % 12 === pc) cands.push({ m, inv: pc !== c.root });
      let best = null, bs = Infinity;
      cands.forEach(o => {
        let cost = o.inv ? 1.6 : 0;
        if (s.notes[0] === spans.find(x => x.phrase === s.phrase).notes[0] && o.inv) cost += 1.5;   // フレーズの頭は根音
        if (prev !== null) { const d = Math.abs(o.m - prev); cost += d === 0 ? 0.6 : d <= 2 ? 0 : d / 4; }
        else cost += Math.abs(o.m - 35) / 6;
        if (i === spans.length - 1 && o.inv) cost += 5;
        if (cost < bs) { bs = cost; best = o.m; }
      });
      out.push(best); prev = best;
    });
    return out;
  }

  /* ================= 7.5 打楽器（ボイパ）をジャンルの楽器で鳴らす：割り当て表を差し替えれば他ジャンルに転用できる ================= */
  // 各項目：[楽器, 音の決め方, 音量の係数, 長さ(秒)]。音の決め方：'root'=和音の根音、'fifth'、'tone'=和音の音（高め）、'b2'=半音上（不穏）、0=音程なし
  const KITS = {
    sodai:  { kick: [['bd', 0, 0.95, 1.5], ['tmp', 'root', 0.75, 1.2]], snare: [['sn', 0, 0.85, 0.4]], hat: [['vls', 'tone', 0.45, 0.15]], open: [['cym', 0, 0.45, 2.5]] },
    battle: { kick: [['bd', 0, 1.0, 1.2], ['tmp', 'root', 0.8, 1.0], ['cbs', 'root', 0.8, 0.2]], snare: [['sn', 0, 0.95, 0.4], ['tbn', 'chord', 0.6, 0.25]], hat: [['vls', 'tone', 0.5, 0.12]], open: [['cym', 0, 0.6, 2.5], ['tam', 0, 0.3, 3]] },
    kando:  { kick: [['tmp', 'root', 0.55, 1.5]], snare: [['pno', 'chord', 0.5, 1.2]], hat: [['pno', 'tone', 0.35, 0.6]], open: [['roll', 0, 0.35, 2.0]] },
    horror: { kick: [['tam', 0, 0.45, 3], ['cbs', 'root', 0.7, 0.3]], snare: [['vcs', 'b2', 0.7, 0.25], ['vcs', 'root', 0.7, 0.25]], hat: [['vls', 'b2', 0.4, 0.12]], open: [['roll', 0, 0.4, 2.0]] }
  };
  function drumNotes(kit, type, vel, c, F = null) {
    const out = [];
    const list = [...(KITS[kit] || KITS.sodai)[type]];
    // 声の特徴で楽器を変える（同じ「パン」でも、声っぽい音と息っぽい音で鳴らし分ける）
    if (F) {
      if (type === 'kick' && F.decay > 0.12) list.push(['tam', 0, 0.22, 2.5]);                 // 長く響く「ドゥーン」→ 銅鑼を薄く
      if (type === 'kick' && F.cen > 200) list.push(['cbs', 'root', 0.6, 0.2]);                // 硬い「ドッ」→ 低弦で輪郭
      if (type === 'snare' && F.flat < 0.08) list.push(['vcs', 'chord', 0.65, 0.2], ['vls', 'tone', 0.5, 0.15]);   // 声の混じった「パッ」→ 弦の一撃
      if (type === 'snare' && vel > 0.85) list.push(['hnf', 'chord', 0.6, 0.3]);               // 強い「パン！」→ ホルンの一撃
      if (type === 'open' && F.decay > 0.3) { const i = list.findIndex(x => x[0] === 'cym'); if (i >= 0) list[i] = ['roll', 0, 0.45, 2.0]; }
    }
    list.forEach(([inst, how, k, d]) => {
      const v = clamp(vel * k, 0.05, 1);
      if (inst === 'bd') { out.push([v > 0.6 ? 'bdf' : 'bdp', 0, v, d]); return; }
      if (!how) { out.push([inst, 0, v, d]); return; }
      const lo = { tmp: 40, cbs: 28, vcs: 40, vls: 76, tbn: 50, pno: 72, hnf: 55 }[inst] || 48;
      if (how === 'root') out.push([inst, near(c.root, lo), v, d]);
      else if (how === 'fifth') out.push([inst, near(c.tones[2], lo), v, d]);
      else if (how === 'b2') out.push([inst, near((c.root + 1) % 12, lo), v, d]);
      else if (how === 'tone') out.push([inst, near(c.tones[(Math.random() * 3) | 0], lo), v, d]);
      else if (how === 'chord') c.tones.forEach(pc => out.push([inst, near(pc, lo), v * 0.8, d]));
    });
    return out;
  }
  // ボイパの打音を拍に寄せる。mode 'take'＝その録音の時刻のまま（補正の強さで拍へ）、'loop'＝別に録ったパターンを曲全体で繰り返す
  function placeDrums(drums, nt, amount) {
    const r = Math.pow(clamp(amount, 0, 1), 0.85);
    return drums.events.map(e => {
      const b = nt.beatOf(e.t), bq = Math.round(b * 4) / 4;
      return { ...e, raw: e.t, t: e.t + r * (nt.timeOf(bq) - e.t), beat: bq };
    });
  }
  function loopPattern(drums) {         // 別テイクのボイパ → 1・2・4小節のパターン（拍の位置）に
    const pn = drums.events.map(e => ({ t: e.t, d: 0.1 }));
    const nt = notate(pn);
    const beats = drums.events.map(e => ({ type: e.type, vel: e.vel, F: e.F, b: Math.round(nt.beatOf(e.t) * 4) / 4 }));
    const span = Math.max(...beats.map(x => x.b)) + 0.25;
    const B = nt.bpb || 4;
    const bars = span <= B + 0.5 ? 1 : span <= 2 * B + 0.5 ? 2 : 4;
    return { bars, B, hits: beats.filter(x => x.b < bars * B).map(x => ({ ...x, b: ((x.b % (bars * B)) + bars * B) % (bars * B) })) };
  }

  /* ================= 8. 編曲（壮大・歌に合わせる） ================= */
  const fitOctave = (mel, lo, hi) => {
    let best = 0, bs = -1e9;
    for (let o = -36; o <= 36; o += 12) {
      let s = 0; mel.forEach(x => { const m = x.m + o; s -= m < lo ? (lo - m) * 2 : m > hi ? (m - hi) * 2 : 0; });
      s -= Math.abs(mel.reduce((a, x) => a + x.m + o, 0) / mel.length - (lo + hi) / 2) * 0.05;
      if (s > bs) { bs = s; best = o; }
    }
    return best;
  };
  const near = (pc, lo) => { let m = lo; while (((m % 12) + 12) % 12 !== pc) m++; return m; };

  function arrange(notes, key, H, nt, amount = 0, opts = {}) {
    const drums = opts.drums && opts.drums.events && opts.drums.events.length >= 3 ? opts.drums : null;
    const kit = opts.kit || 'sodai';
    const INTRO = 4.0;
    const ev = [];
    const add = (inst, m, t, d, v, a = 0.05, r = 0.6) => { const o = { inst, m, t: t + INTRO, d: Math.max(0.05, d), v: clamp(v, 0.04, 1), a, r }; ev.push(o); return o; };
    const { spans, phrases: ph } = H;
    const nP = ph.length;
    const lastNote = notes[notes.length - 1], endT = lastNote.t + lastNote.d;
    // ---- 曲の構成（繰り返しを見つけて A・B・サビ・再現）から、場面ごとの盛り上がりを決める ----
    const ST = nt ? structure(notes, nt, ph) : null;
    const useST = !!(ST && ST.anyRepeat && ST.secs.length >= 2);
    let grp, nG, gInt, inten, climaxG, secs = null;
    if (!opts.build) {
      /* 標準：勝手に「静かな始まり→サビ」を作らない。最初からしっかり鳴らし、
         強弱は歌った声の大きさだけに従う（大きく歌った所が一番盛り上がる） */
      if (useST) { secs = ST.secs; grp = ST.phraseSec; nG = secs.length; }
      else { grp = []; let gs = 0; ph.forEach((p, i) => { grp[i] = i ? grp[i - 1] : 0; if (i > 0 && p[0].t - ph[gs][0].t >= 6) { grp[i] = grp[i - 1] + 1; gs = i; } }); nG = grp[nP - 1] + 1; }
      const pa = ph.map(p => { const w = p.reduce((a, x) => a + x.d, 0); return p.reduce((a, x) => a + (x.amp || 0.5) * x.d, 0) / Math.max(0.01, w); });
      const hi = maxOf(pa), lo = Math.min(...pa), sp = hi - lo;
      inten = pa.map(a => 0.72 + 0.28 * (sp > 0.08 ? (a - lo) / sp : 1));
      gInt = [...Array(nG)].map((_, g) => { const v = inten.filter((_, i) => grp[i] === g); return v.length ? maxOf(v) : 0.8; });
      climaxG = gInt.indexOf(maxOf(gInt));
    } else if (useST) {
      secs = ST.secs; grp = ST.phraseSec; nG = secs.length;
      const fixed = secs.map(sc => sc.kind === 'gap' ? null : sc.isChorus ? (sc.occ === sc.total ? 1 : 0.8)
        : sc.isTheme ? (sc.occ === 1 ? 0.3 : sc.occ === sc.total && !secs.some(x => x.isChorus) ? 1 : Math.min(0.75, 0.3 + 0.2 * sc.occ)) : null);
      const rng = secs.map(() => [0, 0]);
      secs.forEach((sc, i) => {
        if (fixed[i] !== null) { rng[i] = [fixed[i], fixed[i]]; return; }
        const prev = i ? rng[i - 1][1] : 0.25;
        let nx = 0.8; for (let j = i + 1; j < secs.length; j++) if (fixed[j] !== null) { nx = fixed[j]; break; }
        if (sc.kind === 'gap') { rng[i] = [prev, prev]; return; }
        const st0 = clamp(prev + 0.12, 0.3, 0.7), en = Math.max(st0, Math.min(0.85, nx - 0.05));     // 展開：だんだん盛り上げて次へつなぐ
        rng[i] = [st0, en];
      });
      gInt = rng.map(r => r[1]);
      inten = ph.map((p, i) => {
        const g = grp[i], sc = secs[g], [a0, a1] = rng[g];
        const f = clamp((p[0].t - sc.t0) / Math.max(0.5, sc.t1 - sc.t0), 0, 1);
        return a0 + (a1 - a0) * f;
      });
      climaxG = 0; secs.forEach((sc, i) => { if (sc.kind !== 'gap' && rng[i][1] >= rng[climaxG][1] && grp.includes(i)) climaxG = i; });
    } else {
      // 繰り返しが見つからないとき：6秒以上のまとまりを場面にして、だんだん盛り上げる
      grp = []; let gs = 0;
      ph.forEach((p, i) => { grp[i] = i ? grp[i - 1] : 0; if (i > 0 && p[0].t - ph[gs][0].t >= 6) { grp[i] = grp[i - 1] + 1; gs = i; } });
      nG = grp[nP - 1] + 1;
      const maxM = maxOf(notes.map(x => x.m));
      climaxG = 0;
      ph.forEach((p, i) => { if (maxOf(p.map(x => x.m)) >= maxM - 1 && grp[i] >= climaxG && grp[i] >= Math.floor(nG / 2)) climaxG = grp[i]; });
      if (nG > 1 && climaxG === 0) climaxG = nG - 1;
      gInt = [...Array(nG)].map((_, g) => g === climaxG ? 1 : clamp(0.3 + 0.55 * g / Math.max(1, nG - 1), 0, 0.85));
      inten = ph.map((_, i) => gInt[grp[i]]);
    }
    let climax = ph.findIndex((_, i) => grp[i] === climaxG); if (climax < 0) climax = nP - 1;
    // テーマ（前奏・間奏・後奏で楽団が奏でる旋律）：サビがあればサビ、なければ冒頭の旋律
    const themeP = (() => {
      if (useST) { const cs = secs.findIndex(x => x.isChorus); const g = cs >= 0 ? cs : secs.findIndex(x => x.isTheme); const i = grp.indexOf(g); if (i >= 0) return ph[i].length >= 3 ? ph[i] : (ph[i + 1] || ph[i]); }
      return ph[0];
    })();
    // 旋律の音が鳴っているか（伴奏を引っ込める判定用）
    const melOn = t => notes.some(x => t >= x.t - 0.05 && t < x.t + x.d + 0.05);
    // 和音の弦・低音の「息づかい」：フレーズの山に向かってふくらみ、旋律が鳴っている間は少し引っ込み、間でふくらむ
    const phOf = t => { let k = 0; ph.forEach((p, i) => { if (p[0].t <= t + 0.05) k = i; }); return k; };
    function breathe(t0, d, duck = 0.5) {
      const env = []; const n = Math.max(2, Math.min(40, Math.ceil(d / 0.25)));
      for (let k = 0; k <= n; k++) {
        const t = t0 + d * k / n, p = ph[phOf(t)], pe = p[p.length - 1].t + p[p.length - 1].d;
        const pk = p.reduce((a, x) => x.m > a.m ? x : a, p[0]).t;
        const arc = t < pk ? 0.75 + 0.35 * clamp((t - p[0].t) / Math.max(0.3, pk - p[0].t), 0, 1) : 1.1 - 0.35 * clamp((t - pk) / Math.max(0.3, pe - pk), 0, 1);
        env.push([k / n, clamp(arc * (melOn(t) ? duck : 1.15), 0.2, 1.4)]);
      }
      return env;
    }
    const tonic = key.tonic, tc = (key.mode === 'major' ? [0, 4, 7] : [0, 3, 7]).map(x => (x + tonic) % 12);
    const oVln = fitOctave(notes, 67, 88), oHn = fitOctave(notes, 57, 77), oTpt = fitOctave(notes, 62, 80), oCho = fitOctave(notes, 60, 76), oVc = fitOctave(notes, 48, 64);

    // ---- 前奏：主和音の湧き上がり＋旋律の最初の動機をホルンが遠くで予告（テーマの「お披露目」） ----
    const pre = bestVoicing(tc, 55, 76, null, 76);
    pre.forEach(m => add(m >= 60 ? 'vln' : 'vla', m, -INTRO + 0.1, INTRO + 0.4, 0.3, 1.8, 0.8));
    add('cb', near(tonic, 28), -INTRO + 0.1, INTRO + 0.4, 0.5, 1.4, 0.8);
    add('vc', near(tonic, 40), -INTRO + 0.1, INTRO + 0.4, 0.45, 1.4, 0.8);
    const motif = themeP.slice(0, Math.min(5, themeP.length));
    const mLen = motif[motif.length - 1].t + motif[motif.length - 1].d - motif[0].t;
    const mScale = Math.min(1.25, 1.9 / Math.max(0.4, mLen));        // 予告は少しゆったり
    motif.forEach(x => add('hnp', x.m + oHn, -INTRO + 0.9 + (x.t - motif[0].t) * mScale, x.d * mScale + 0.05, 0.42, 0.08, 0.6));
    timpRoll(add, near(tonic, 40), -1.7, 1.7, 0.2, 0.8);

    // ---- 歌っていない「間」：短い間は旋律の終わりをこだまで返し、長い間は楽団がテーマを奏でる（間奏） ----
    const fills = [];
    ph.forEach((p, i) => {
      if (i === nP - 1) return;
      const g0 = p[p.length - 1].t + p[p.length - 1].d, g1 = ph[i + 1][0].t, gap = g1 - g0;
      if (gap < 1.0) return;
      const long = gap >= 2.4, srcP = long ? themeP : p;
      let src = long ? srcP.slice(0, 8) : srcP.slice(-3);
      const avail = gap - 0.35;
      const lenOf = a => a[a.length - 1].t + a[a.length - 1].d - a[0].t;
      while (src.length > 2 && lenOf(src) * 0.8 > avail) src = long ? src.slice(0, -1) : src.slice(1);
      const L = lenOf(src), sc = Math.min(1.15, avail / Math.max(0.2, L));
      if (sc < 0.55) return;
      const st = g0 + 0.15;
      const map = t => st + (t - src[0].t) * sc;
      // 元の旋律についていた和音を、そのまま運ぶ
      const ch = spans.filter(sp => sp.notes.some(x => src.includes(x))).map(sp => ({ t: Math.max(st, map(sp.t)), chord: sp.chord }));
      fills.push({ st, en: map(src[src.length - 1].t + src[src.length - 1].d), long, after: i, notes: src.map(x => ({ m: x.m, t: map(x.t), d: x.d * sc, amp: x.amp })), chords: long ? ch : [] });
    });
    const cutAt = t => { const f = fills.find(f => f.long && f.st > t - 0.01); return f ? f.st : Infinity; };

    // ---- 和音の区間 ----
    const bass = bassLine(spans);
    let prevV = pre, prevCounter = null;
    spans.forEach((s, i) => {
      const I = inten[s.phrase], c = s.chord, d = Math.min(s.end, cutAt(s.t)) - s.t + 0.12, g = grp[s.phrase];
      const pcs = c.rich ? [...c.tones, ...c.color.slice(0, 1)] : c.tones;
      // 低音：最初の場面は主音を保ったまま（保続音）、そのあとはなめらかな線
      const firstG = g === 0 && nG > 2;
      const b = firstG ? near(tonic, 28) : bass[i];
      const envB = breathe(s.t, d, 0.85);
      add('cb', b, s.t, d, 0.3 + 0.55 * I, 0.08, 0.5).env = envB;
      add('vc', b + 12, s.t, d, 0.24 + 0.45 * I, 0.08, 0.5).env = envB;
      // 弦の和音：旋律より下に、前の和音から最小の動きで
      const melLow = Math.min(...s.notes.map(x => x.m)) + oVln;
      // 和音は旋律より十分下（5度以上）に置き、旋律と同じヴァイオリンで重ならないよう、ビオラ中心に
      const vo = bestVoicing(pcs, 50, 76, prevV, clamp(melLow - 7, 62, 76), 4);
      const envP = breathe(s.t, d, I < 0.45 ? 0.38 : 0.5);   // 静かな場面（ソロ）は、旋律の間しっかり引っ込む
      vo.forEach(m => { add(m >= 67 ? 'vln' : 'vla', m, s.t, d, (0.12 + 0.38 * I) * (0.55 + 0.45 * I), g === 0 ? 0.4 : 0.18, 0.7).env = envP; });
      prevV = vo;
      // 対旋律：2つ目以降の場面で、和音の音を一歩ずつ動く内声（チェロ→ホルン）
      if (g >= 1 && g !== climaxG) {
        const melPc = s.notes.map(x => pcOf(x.m));
        const opts = []; for (let m = 50; m <= 66; m++) if (pcs.includes(m % 12) && !melPc.slice(0, 1).includes(m % 12)) opts.push(m);
        let cm = opts[0];
        if (prevCounter !== null && opts.length) cm = opts.reduce((b2, m) => Math.abs(m - prevCounter) < Math.abs(b2 - prevCounter) && m !== prevCounter ? m : b2, opts[0]);
        if (cm !== undefined) { add(g % 2 ? 'vc' : 'hnp', cm, s.t, d, 0.26 + 0.3 * I, 0.25, 0.6).env = breathe(s.t, d, 0.45); prevCounter = cm; }
      }
      if (I > 0.62) {
        add('tba', near(c.root, 28), s.t, d, 0.3 + 0.5 * I, 0.06, 0.5).env = envB;
        bestVoicing(c.tones, 48, 62, null, 62, 3).forEach(m => { add('tbn', m, s.t, d, 0.22 + 0.4 * I, 0.06, 0.5).env = envP; });
      }
      if (I > 0.8) bestVoicing(pcs, 52, Math.min(72, melLow - 5), null, Math.min(72, melLow - 5), 4).forEach(m => { add('cho', m, s.t, d, 0.35 + 0.4 * I, 0.25, 0.8).env = envP; });
    });

    // ---- 拍に合わせた伴奏（歌のテンポの揺れを追った拍の上で鳴らす） ----
    if (nt) {
      const T = nt.timeOf, T0 = nt.T0;
      const B = nt.bpb || 4, E8 = 2 * B;
      const lastBeat = Math.ceil(Math.max(...nt.beats.map(b => b.e)) / B) * B;
      const phIdxAt = t => { let k = 0; ph.forEach((p, i) => { if (p[0].t <= t + 0.05) k = i; }); return k; };
      const harm = [...spans.map(sp => ({ t: sp.t, chord: sp.chord })), ...fills.flatMap(f => f.chords)].sort((a, b) => a.t - b.t);
      const chordAt = t => { let c = harm[0].chord; harm.forEach(sp => { if (sp.t <= t + 0.05) c = sp.chord; }); return c; };
      // 刻みの強弱：4拍子は 3+3+2、3拍子は「ズン・チャッ・チャッ」、2拍子は行進
      const ACC = B === 4 ? [1, .55, .7, 1, .55, .75, 1, .6] : B === 3 ? [1, .45, .8, .45, .8, .45] : [1, .55, .85, .6];
      const sceneStartBars = new Set();
      ph.forEach((p, i) => { if (i > 0 && grp[i] !== grp[i - 1]) sceneStartBars.add(Math.round((nt.beats[notes.indexOf(p[0])].s) / B)); });
      for (let b = -2; b < lastBeat / B; b++) {
        for (let e = 0; e < E8; e++) {
          const sb = b * B + e / 2, tb = T(sb), tn = T(sb + 0.5);
          if (tb < -INTRO + 1.2 || tb > endT + 0.05) continue;
          const intro = tb < notes[0].t - 0.05;
          const pi = phIdxAt(tb), I = intro ? (opts.build ? 0.2 : 0.6) : inten[pi], g = intro ? -1 : grp[pi];
          const c = intro ? { root: tonic, tones: tc } : chordAt(tb);
          const r0 = near(c.root, 36), fifth = near(c.tones[2], r0 + 1), third = near(c.tones[1], r0 + 12);
          // ピアノの分散和音（静かな場面〜中盤）。山場は和音を力強く打つ
          if (g !== climaxG) {
            const arp = B === 3 ? [r0, fifth, r0 + 12, third, fifth + 12 > 84 ? fifth : fifth + 12, third]
              : B === 2 ? [r0, fifth, r0 + 12, third] : [r0, fifth, r0 + 12, third, fifth + 12 > 84 ? fifth : fifth + 12, third, r0 + 12, fifth];
            add('pno', arp[e], tb, (tn - tb) * 2.2, (0.24 + 0.24 * I + (e === 0 ? 0.08 : 0)) * (melOn(tb) ? (I < 0.45 ? 0.3 : 0.6) : (I < 0.45 ? 0.75 : 1.05)), 0.003, 0.5);
          } else if (e === 0 || (B === 4 && e === 4)) {
            bestVoicing(c.tones, 52, 72, null, 72, 4).forEach(m => add('pnf', m, tb, (tn - tb) * 3.5, 0.7, 0.002, 0.6));
            add('pnf', near(c.root, 33), tb, (tn - tb) * 3.5, 0.75, 0.002, 0.6);
          } else if (B !== 4 && e % 2 === 0) bestVoicing(c.tones, 55, 72, null, 72, 3).forEach(m => add('pnf', m, tb, (tn - tb) * 1.6, 0.5, 0.002, 0.4));
          if (intro) continue;
          // 低弦の刻み（中盤から）：3+3+2 のアクセントで追い立てる
          if (I >= 0.55) {
            const v = (0.35 + 0.4 * I) * ACC[e];
            if (B === 3) {      // 3拍子：1拍目に低音、2・3拍目に和音（ワルツ・メヌエットの形）
              if (e === 0) { add('cbs', near(c.root, 28), tb, (tn - tb) * 1.6, v, 0.002, 0.2); add('vcs', near(c.root, 40), tb, (tn - tb) * 1.6, v * 0.9, 0.002, 0.2); }
              else if (e % 2 === 0) { bestVoicing(c.tones, 50, 62, null, 62, 3).forEach(m => add('vcs', m, tb, (tn - tb) * 0.9, v * 0.75, 0.002, 0.15)); add('vls', near(c.tones[1], 76), tb, (tn - tb) * 0.8, v * 0.6, 0.002, 0.12); }
            } else {
              add('vcs', near(c.root, 40), tb, (tn - tb) * 0.9, v, 0.002, 0.15);
              add('cbs', near(c.root, 28), tb, (tn - tb) * 0.9, v * 0.9, 0.002, 0.15);
            }
          }
          // ティンパニ・大太鼓・スネア（ボイパがあるときは、ボイパの方を使う）
          if (drums) continue;
          if (I >= 0.45 && (e === 0 || (B === 4 && e === 4))) add('tmp', e === 0 ? near(c.root, 40) : near(c.tones[2], 40), tb, 1.2, 0.4 + 0.35 * I + (e === 0 ? 0.08 : 0), 0.002, 0.9);
          if (I >= 0.6 && e === 0) add(I >= 0.8 ? 'bdf' : 'bdp', 0, tb, 1.5, 0.45 + 0.4 * I, 0.002, 0.8);
          if (B === 4 && I >= 0.8 && (e === 3 || e === 4)) add('bdp', 0, tb, 1.2, 0.5 + 0.3 * I, 0.002, 0.6);
          const back = B === 4 ? (e === 2 || e === 6) : B === 3 ? (e === 2 || e === 4) : e === 2;     // 裏の拍
          if (I >= 0.75 && back) { add('sn', 0, tb, 0.3, B === 3 ? 0.22 : 0.3, 0.002, 0.1); if (B !== 3) add('sn', 0, tb + (tn - tb) / 2, 0.3, 0.22, 0.002, 0.1); }
          if (I >= 0.55 && ((b + 1) % 4 === 0) && e >= E8 / 2) {   // 4小節ごとの区切りでスネアのロール
            for (let k = 0; k < 2; k++) add('sn', 0, tb + k * (tn - tb) / 2, 0.25, 0.18 + 0.1 * (e - 4) + 0.05 * k, 0.002, 0.1);
          }
          if (e === 0 && sceneStartBars.has(b) && g !== climaxG) add('cym', 0, tb, 3, 0.45, 0.002, 1.5);
        }
      }
    }

    // ---- ボイパ：検出した打音を、ジャンルの楽器で鳴らす ----
    let drumMarks = [];
    if (drums && nt) {
      const phIdx = t => { let k = 0; ph.forEach((p, i) => { if (p[0].t <= t + 0.05) k = i; }); return k; };
      const chordAt2 = t => { let c = spans[0].chord; spans.forEach(sp => { if (sp.t <= t + 0.05) c = sp.chord; }); return c; };
      let hits = [];
      if (drums.mode === 'loop') {
        const pat = loopPattern(drums), BB = nt.bpb || 4, L = pat.bars * BB;
        const firstBar = Math.floor(nt.beats[0].s / BB) * BB, lastB = Math.max(...nt.beats.map(b => b.e));
        for (let b0 = firstBar; b0 < lastB; b0 += L) pat.hits.forEach(h => {
          const sb = b0 + h.b, t = nt.timeOf(sb);
          if (t < notes[0].t - 0.05 || t > endT) return;
          if (inten[phIdx(t)] < 0.4 && h.type !== 'kick') return;     // 静かな場面はドンだけ
          hits.push({ t, type: h.type, vel: h.vel, F: h.F, beat: sb });
        });
      } else hits = placeDrums(drums, nt, amount);
      hits.forEach(h => {
        const I = inten[phIdx(h.t)];
        drumNotes(kit, h.type, h.vel * (0.55 + 0.45 * I), chordAt2(h.t), h.F).forEach(([inst, m, v, d]) => add(inst, m, h.t, d, v, 0.002, 0.3));
      });
      drumMarks = hits.map(h => ({ beat: h.beat, type: h.type, t: h.t + INTRO }));
    }

    // ---- 旋律：場面ごとに担当、フレーズの中で山なりに抑揚 ----
    ph.forEach((p, pi) => {
      const I = inten[pi], g = grp[pi];
      let role;
      if (useST) {
        const sc = secs[g];
        role = g === climaxG ? 'tutti' : sc.isChorus ? 'both' : sc.isTheme ? (sc.occ === 1 ? 'horn' : 'both') : I < 0.55 ? 'violin' : 'both';
      } else role = g === climaxG || (g === nG - 1 && nG > 2) ? 'tutti' : ['horn', 'violin', 'both'][g % 3];
      const pMax = maxOf(p.map(x => x.m)), pk = p.findIndex(x => x.m === pMax);
      p.forEach((x, j) => {
        const arc = p.length > 1 ? 1 - Math.abs(j - pk) / Math.max(pk, p.length - 1 - pk, 1) : 1;   // 山の頂点で一番強く
        const v = clamp(0.28 + 0.28 * x.amp + 0.38 * I + 0.12 * arc, 0, 1);
        // 旋律は「主役」：少し前に出し、響きを控えめにして輪郭をはっきり。次の音へなめらかにつなぐ
        const nx = p[j + 1], dd = nx ? Math.max(x.d, Math.min(nx.t - x.t + 0.06, x.d + 0.25)) : x.d;
        const L = (inst, m, vv, a, r) => { add(inst, m, x.t, dd, vv, a, r).lead = true; };
        if (role !== 'violin') L(v > 0.8 ? 'hnf' : 'hnp', x.m + oHn, v, 0.04, 0.35);
        if (role === 'horn') add('vln', x.m + oVln, x.t, dd, v * 0.45, 0.1, 0.4);   // ホルンのソロに、ヴァイオリンを薄く重ねて輪郭を出す
        if (role !== 'horn') { L('vln', x.m + oVln, v, 0.06, 0.4); if (role !== 'violin') add('vla', x.m + oVln - 12, x.t, dd, v * 0.45, 0.08, 0.4); }
        if (role === 'tutti') { L('tpt', x.m + oTpt, v * 0.9, 0.03, 0.35); add('cho', x.m + oCho, x.t, dd, v * 0.65, 0.1, 0.4); add('vc', x.m + oVc, x.t, dd, v * 0.5, 0.06, 0.35); }
      });
      const t0 = p[0].t, root = (spans.find(s => s.phrase === pi) || spans[0]).chord.root;
      const newScene = pi === 0 || grp[pi] !== grp[pi - 1];
      if (!nt || I < 0.45) add('tmp', near(root, 40), t0, 1.5, 0.45 + 0.4 * I, 0.002, 1.2);
      if (pi > 0 && newScene) timpRoll(add, near(root, 40), t0 - 1.2, 1.2, 0.2, 0.4 + 0.45 * I);
      if (pi === climax) {
        add('roll', 0, t0 - 3.2, 3.3, 0.55, 1.5, 0.15);
        add('cym', 0, t0, 4, 0.8, 0.002, 2); add('bdf', 0, t0, 3, 0.9, 0.002, 1.5); add('tam', 0, t0, 6, 0.55, 0.002, 3);
        // 山場の頭に金管の一撃
        const cc = (spans.find(s => s.phrase === pi) || spans[0]).chord;
        bestVoicing(cc.tones, 55, 74, null, 74, 3).forEach(m => add('hnf', m, t0, 0.6, 0.9, 0.01, 0.4));
      }
    });

    // ---- 間：こだま（短い間）と間奏（長い間） ----
    fills.forEach(f => {
      const I = inten[f.after];
      const prevRole = useST ? secs[grp[f.after]] : null;
      const inst = f.long ? null : (prevRole && prevRole.isTheme && prevRole.occ === 1) ? 'vln' : 'hnp';
      f.notes.forEach((x, j) => {
        const v = clamp(0.3 + 0.3 * I + 0.1 * x.amp, 0, 0.85);
        if (f.long) {
          add(I > 0.7 ? 'hnf' : 'hnp', x.m + oHn, x.t, x.d, v, 0.04, 0.35).lead = true;
          add('vln', x.m + oVln, x.t, x.d, v * 0.85, 0.06, 0.4).lead = true;
          if (I > 0.7) add('tpt', x.m + oTpt, x.t, x.d, v * 0.75, 0.03, 0.35);
        } else add(inst, x.m + (inst === 'vln' ? oVln : oHn), x.t, x.d, v * 0.8, 0.05, 0.4).fillMel = true;
      });
      if (f.long) f.chords.forEach((c, k) => {
        const e = k < f.chords.length - 1 ? f.chords[k + 1].t : f.en + 0.3, d = e - c.t + 0.1;
        bestVoicing(c.chord.tones, 50, 72, null, 72, 4).forEach(m => add(m >= 67 ? 'vln' : 'vla', m, c.t, d, 0.2 + 0.35 * I, 0.15, 0.6));
        add('cb', near(c.chord.root, 28), c.t, d, 0.35 + 0.5 * I, 0.05, 0.5); add('vc', near(c.chord.root, 40), c.t, d, 0.3 + 0.4 * I, 0.05, 0.5);
      });
    });

    // ---- 後奏：テーマをもう一度、全員で（ある程度長い曲だけ） ----
    let codaEnd = endT, codaChord = null;
    if (useST && endT > 14) {
      let src = themeP.slice(0, 6);
      const lenOf = a => a[a.length - 1].t + a[a.length - 1].d - a[0].t;
      while (src.length > 3 && lenOf(src) > 3.2) src = src.slice(0, -1);
      const st = endT + 0.45, sc = Math.min(1.2, 3.4 / Math.max(0.3, lenOf(src)));
      const map = t => st + (t - src[0].t) * sc;
      src.forEach(x => {
        const v = clamp(0.75 + 0.2 * x.amp, 0, 1);
        add('hnf', x.m + oHn, map(x.t), x.d * sc, v, 0.03, 0.35).lead = true;
        add('vln', x.m + oVln, map(x.t), x.d * sc, v, 0.05, 0.4).lead = true;
        add('tpt', x.m + oTpt, map(x.t), x.d * sc, v * 0.85, 0.03, 0.35);
        add('cho', x.m + oCho, map(x.t), x.d * sc, v * 0.6, 0.08, 0.4);
      });
      const chs = spans.filter(sp => sp.notes.some(x => src.includes(x)));
      chs.forEach((sp, k) => {
        const t = Math.max(st, map(sp.t)), e = k < chs.length - 1 ? map(chs[k + 1].t) : map(src[src.length - 1].t + src[src.length - 1].d) + 0.1, d = e - t + 0.1;
        bestVoicing(sp.chord.tones, 50, 72, null, 72, 4).forEach(m => add(m >= 67 ? 'vln' : 'vla', m, t, d, 0.7, 0.05, 0.4));
        add('cb', near(sp.chord.root, 28), t, d, 0.85, 0.03, 0.4); add('tba', near(sp.chord.root, 28), t, d, 0.75, 0.03, 0.4);
        add('tmp', near(sp.chord.root, 40), t, 1.2, 0.8, 0.002, 0.9); add('bdf', 0, t, 1.5, 0.75, 0.002, 0.8);
        codaChord = sp.chord;
      });
      add('cym', 0, st, 3, 0.7, 0.002, 1.5);
      codaEnd = map(src[src.length - 1].t + src[src.length - 1].d);
    }

    // ---- 終わり：主和音で大げさに「ジャーン！」（最後の和音が主和音でなければ一段はさむ） ----
    const E = codaEnd + 0.35, L = 4.4;
    const lastChord = codaChord || spans[spans.length - 1].chord;
    if (lastChord.root !== tonic) {
      const dom = mk(VOCAB[key.mode].find(c => c[0] === 'V'), key);
      bestVoicing(dom.tones, 55, 79, prevV, 79).forEach(m => add(m >= 60 ? 'vln' : 'vla', m, codaEnd, 0.4, 0.8, 0.02, 0.2));
      add('cb', near(dom.root, 28), codaEnd, 0.4, 0.8, 0.02, 0.2);
    }
    timpRoll(add, near(tonic, 40), codaEnd - 0.9, 0.9, 0.3, 0.9);
    add('roll', 0, E - 2.2, 2.3, 0.4, 1.2, 0.1);
    bestVoicing(tc, 55, 84, null, 84, 6).forEach(m => add(m >= 60 ? 'vln' : 'vla', m, E, L, 0.9, 0.03, 1.4));
    bestVoicing(tc, 52, 72, null, 72, 4).forEach(m => add('hnf', m, E, L, 0.95, 0.02, 1.2));
    bestVoicing(tc, 60, 79, null, 79, 3).forEach(m => add('tpt', m, E, L, 0.85, 0.02, 1.2));
    bestVoicing(tc, 48, 62, null, 62, 3).forEach(m => add('tbn', m, E, L, 0.9, 0.02, 1.2));
    bestVoicing(tc, 55, 74, null, 74, 4).forEach(m => add('cho', m, E, L, 0.9, 0.05, 1.5));
    add('tba', near(tonic, 28), E, L, 0.95, 0.02, 1.2);
    add('cb', near(tonic, 28), E, L, 0.95, 0.02, 1.2); add('vc', near(tonic, 40), E, L, 0.95, 0.02, 1.2);
    add('cym', 0, E, 5, 0.95, 0.002, 2.5); add('bdf', 0, E, 3, 1, 0.002, 1.5); add('tam', 0, E, 7, 0.7, 0.002, 3);
    add('tmp', near(tonic, 40), E, 2.5, 1, 0.002, 1.5);
    timpRoll(add, near(tonic, 40), E + 0.1, L - 0.6, 0.6, 0.15);

    const ictus = [];
    spans.forEach(s => ictus.push({ t: s.t + INTRO, w: 0.6 + 0.4 * inten[s.phrase] }));
    notes.forEach(x => ictus.push({ t: x.t + INTRO, w: 0.25 + 0.2 * x.amp }));
    ph.forEach((p, i) => ictus.push({ t: p[0].t + INTRO, w: i === climax ? 1.3 : (i === 0 || grp[i] !== grp[i - 1]) ? 1.0 : 0.7 }));
    motif.forEach(x => ictus.push({ t: 0.9 + (x.t - motif[0].t) * mScale, w: 0.45 }));
    ictus.push({ t: E + INTRO, w: 1.6 }, { t: 0.15, w: 0.4 });
    ictus.sort((a, b) => a.t - b.t);
    // 鼻歌の各音の高さ：歌い手の基準の高さ（gT）にそろえ、途中のゆっくりしたずれ（drift）も戻す。
    // 補正が50より上なら、さらに直した音へ近づける。これで楽団と鼻歌の音がぶつからない
    const gT = arrange.noTune ? 0 : median(notes.map(x => x.tune || 0)), kk = clamp((amount - 0.5) * 2, 0, 1);
    const humSeg = amount > 0.02 ? notes.map(x => {
      if (arrange.noTune) return { src: Math.max(0, x.t0 - 0.03), dur: x.d0 + 0.06, at: x.t - 0.03, rate: Math.pow(2, (x.m - x.pf) * kk / 12) };   // 以前の方式（比べる用）
      const sung = (x.pf0 ?? x.pf) + (x.tune || 0), want = x.pf + kk * (x.m - x.pf) + gT;
      return { src: Math.max(0, x.t0 - 0.03), dur: x.d0 + 0.06, at: x.t - 0.03, rate: Math.pow(2, clamp(want - sung, -3, 3) / 12) };
    }) : null;
    fills.forEach(f => f.notes.forEach(x => ictus.push({ t: x.t + INTRO, w: 0.45 })));
    ictus.sort((a, b) => a.t - b.t);
    const sections = [];
    if (useST) secs.forEach(sc => sections.push({ label: sc.label, beat: sc.b0, t: sc.t0 + INTRO }));
    fills.filter(f => f.long).forEach(f => sections.push({ label: '間奏', beat: nt ? nt.beatOf(f.st) : 0, t: f.st + INTRO }));
    sections.sort((a, b) => a.t - b.t);
    if (sections.length && codaEnd > endT) sections.push({ label: '後奏', beat: nt.beatOf(endT + 0.45), t: endT + 0.45 + INTRO });
    /* 伴奏の音を拍の格子（16分音符）にそろえる。歌の出だしの時刻に合わせて鳴らす和音・低音が、
       拍で刻む伴奏と少しずれて「リズムが合っていない」と聞こえていた（2026-12-04 ユーザーの録音で確認） */
    if (nt && nt.beatOf && !arrange.noSnap) ev.forEach(e => {
      if (e.lead || e.t < INTRO - 1e-6 || e.inst === 'tmp' || e.inst === 'roll') return;
      const b = nt.beatOf(e.t - INTRO), bq = Math.round(b * 4) / 4;
      if (Math.abs(b - bq) > 0.02) { const nt2 = nt.timeOf(bq) + INTRO; e.d = Math.max(0.05, e.d + e.t - nt2); e.t = nt2; }
    });
    return { tune: gT, sections, drumMarks, humSeg, ev, INTRO, total: E + L + INTRO + 1.5, ictus, climax, inten, endT: E + INTRO, climaxT: ph[climax][0].t + INTRO };
  }
  // 旋律のない「ボイパだけ」の録音 → ボイパを主役にした壮大な曲（和音は i→VI→III→VII を繰り返す）
  function arrangeDrumsOnly(drums, amount = 0.5, kit = 'sodai') {
    const ev = [], INTRO = 1.2;
    const add = (inst, m, t, d, v, a = 0.05, r = 0.6) => ev.push({ inst, m, t: t + INTRO, d: Math.max(0.05, d), v: clamp(v, 0.04, 1), a, r });
    const key = { tonic: 2, mode: 'minor' };
    const nt = notate(drums.events.map(e => ({ t: e.t, d: 0.1 })));
    const hits = placeDrums(drums, nt, amount);
    const lastBeat = Math.ceil((Math.max(...hits.map(h => h.beat)) + 0.5) / 4) * 4;
    const nBars = Math.max(2, lastBeat / 4);
    const PROG = ['i', 'VI', 'III', 'VII'].map(n => mk(VOCAB.minor.find(c => c[0] === n), key));
    const inten = b => clamp(0.35 + 0.65 * b / Math.max(1, nBars - 1), 0, 1);
    let prevV = null;
    for (let b = 0; b < nBars; b++) {
      const c = PROG[b % 4], t0 = nt.timeOf(b * 4), t1 = nt.timeOf(b * 4 + 4), d = t1 - t0 + 0.1, I = inten(b);
      const vo = bestVoicing(c.tones, 55, 79, prevV, 79); prevV = vo;
      vo.forEach(m => add(m >= 60 ? 'vln' : 'vla', m, t0, d, 0.2 + 0.45 * I, 0.25, 0.6));
      add('cb', near(c.root, 28), t0, d, 0.35 + 0.5 * I, 0.05, 0.5); add('vc', near(c.root, 40), t0, d, 0.3 + 0.45 * I, 0.05, 0.5);
      if (I > 0.45) for (let e = 0; e < 8; e++) { const tb = nt.timeOf(b * 4 + e / 2); add('vcs', near(c.root, 40), tb, 0.2, (0.3 + 0.4 * I) * [1, .55, .7, 1, .55, .75, 1, .6][e], 0.002, 0.15); }
      if (I > 0.6) bestVoicing(c.tones, 52, 72, null, 72, 3).forEach(m => add(I > 0.85 ? 'hnf' : 'hnp', m, t0, d, 0.35 + 0.4 * I, 0.08, 0.5));
      if (I > 0.8) bestVoicing(c.tones, 55, 74, null, 74, 4).forEach(m => add('cho', m, t0, d, 0.5 + 0.4 * I, 0.2, 0.7));
      if (I <= 0.6) for (let e = 0; e < 8; e++) { const r0 = near(c.root, 48); add('pno', [r0, r0 + 7, r0 + 12, r0 + 15 - (c.tones.includes((c.root + 4) % 12) ? -1 : 0), r0 + 12, r0 + 7, r0 + 12, r0 + 7][e], nt.timeOf(b * 4 + e / 2), 0.6, 0.3 + 0.2 * I, 0.003, 0.4); }
    }
    hits.forEach(h => {
      const b = Math.floor(h.beat / 4), c = PROG[((b % 4) + 4) % 4];
      drumNotes(kit, h.type, h.vel * (0.6 + 0.4 * inten(b)), c, h.F).forEach(([inst, m, v, d]) => add(inst, m, h.t, d, v, 0.002, 0.3));
    });
    const E = nt.timeOf(nBars * 4), L = 4.2, tc = PROG[0].tones;
    bestVoicing(tc, 55, 84, null, 84, 6).forEach(m => add(m >= 60 ? 'vln' : 'vla', m, E, L, 0.9, 0.03, 1.4));
    bestVoicing(tc, 52, 72, null, 72, 4).forEach(m => add('hnf', m, E, L, 0.95, 0.02, 1.2));
    bestVoicing(tc, 60, 79, null, 79, 3).forEach(m => add('tpt', m, E, L, 0.85, 0.02, 1.2));
    add('cb', near(2, 28), E, L, 0.95, 0.02, 1.2); add('tba', near(2, 28), E, L, 0.9, 0.02, 1.2);
    add('cym', 0, E, 5, 0.95, 0.002, 2.5); add('bdf', 0, E, 3, 1, 0.002, 1.5); add('tam', 0, E, 7, 0.7, 0.002, 3);
    timpRoll(add, near(2, 40), E - 1.0, 1.0, 0.3, 0.9);
    const ictus = hits.map(h => ({ t: h.t + INTRO, w: h.type === 'kick' ? 0.9 : h.type === 'snare' ? 0.7 : 0.3 })).concat([{ t: E + INTRO, w: 1.6 }]).sort((a, b) => a.t - b.t);
    const spans = []; for (let b = 0; b < nBars; b++) spans.push({ chord: PROG[b % 4], beat: b * 4 });
    const hs = [...hits].sort((p, q) => p.raw - q.raw);
    const humSeg = amount > 0.02 ? hs.map((h, i) => ({ src: Math.max(0, h.raw - 0.01), dur: Math.min(0.45, (i < hs.length - 1 ? hs[i + 1].raw : h.raw + 0.5) - h.raw) + 0.01, at: h.t - 0.01, rate: 1, fade: 0.004 })) : null;
    return { song: { drumMarks: hits.map(h => ({ beat: h.beat, type: h.type, t: h.t + INTRO })), humSeg, ev, INTRO, total: E + L + INTRO + 1.5, ictus, climax: 0, inten: [], endT: E + INTRO, climaxT: 1e9 },
      nt, key, spans, nBars };
  }
  function timpRoll(add, m, t, d, v0, v1) {
    const n = Math.max(2, Math.floor(d * 14));
    for (let k = 0; k < n; k++) add('tmp', m, t + k * d / n, 0.4, v0 + (v1 - v0) * k / n, 0.002, 0.25);
  }

  /* ================= 9. 演奏（Web Audio） ================= */
  const FAMILY = { vls: 'str', pno: 'piano', pnf: 'piano', vcs: 'low', cbs: 'low', sn: 'perc', vln: 'str', vla: 'str', vc: 'low', cb: 'low', hnp: 'brass', hnf: 'brass', tpt: 'brass', tbn: 'lowbrass', tba: 'lowbrass', cho: 'choir', tmp: 'perc', bdf: 'perc', bdp: 'perc', cym: 'perc', tam: 'perc', roll: 'perc' };
  const PAN = { vls: -0.3, pno: -0.1, pnf: -0.1, vcs: 0.2, cbs: 0.3, sn: 0.15, vln: -0.35, vla: 0.15, vc: 0.25, cb: 0.35, hnp: -0.25, hnf: -0.25, tpt: 0.3, tbn: 0.4, tba: 0.35, cho: 0, tmp: 0, bdf: 0, cym: 0.1, tam: -0.1, roll: 0.1 };
  const LEVEL = { vls: 0.6, pno: 0.8, pnf: 0.75, vcs: 0.75, cbs: 0.75, sn: 0.35, vln: 1.0, vla: 0.9, vc: 0.9, cb: 0.95, hnp: 1.3, hnf: 1.25, tpt: 0.85, tbn: 0.8, tba: 0.85, cho: 1.3, tmp: 0.8, bdf: 0.8, bdp: 0.7, cym: 0.45, tam: 0.6, roll: 0.35 };
  const PERC = ['cym', 'tam', 'roll', 'bdf', 'bdp', 'sn'];
  // よく使う楽器から先に読み込む
  const PRIORITY = [['vln', 'vla', 'vc', 'cb', 'hnp', 'tmp', 'pno'], ['hnf', 'tbn', 'tba', 'tpt', 'cym', 'bdf', 'bdp', 'tam', 'roll', 'vcs', 'cbs', 'sn', 'vls'], ['cho', 'pnf']];
  let MAP = null; const cache = {};
  let decoder = null;
  async function loadMap(base) { MAP = await (await fetch(base + 'map.json')).json(); return MAP; }
  // 画面を開いた直後から、操作を待たずに読み込み始める（解析用の別の音声環境で解凍）
  async function preload(base, onProgress) {
    if (!MAP) await loadMap(base);
    decoder = decoder || new OfflineAudioContext(2, 1, 44100);
    const all = PRIORITY.flat().filter(n => MAP[n]);
    const files = []; all.forEach(n => MAP[n].forEach(r => files.push(r.f)));
    let done = 0;
    for (const group of PRIORITY) {
      const fs = []; group.forEach(n => (MAP[n] || []).forEach(r => fs.push(r.f)));
      await Promise.all(fs.map(async f => {
        if (!cache[f]) {
          try {
            const ab = await (await fetch(base + 's/' + f + '.mp3')).arrayBuffer();
            cache[f] = await new Promise((res, rej) => decoder.decodeAudioData(ab, res, rej));
          } catch (e) { console.warn('load fail', f, e); }
        }
        done++; onProgress && onProgress(done / files.length);
      }));
    }
  }
  function pickRegions(inst, m, v) {
    const vel = v * 127, rs = MAP[inst] || [];
    let c = rs.filter(r => r.lo <= m && m <= r.hi && r.lv <= vel && vel <= r.hv);
    if (!c.length) c = rs.filter(r => r.lo <= m && m <= r.hi);
    if (!c.length && rs.length) c = [rs.reduce((b, r) => Math.abs(r.c - m) < Math.abs(b.c - m) ? r : b)];
    return c;
  }
  function makeReverb(ctx, seconds = 2.8) {
    const len = Math.floor(ctx.sampleRate * seconds), ir = ctx.createBuffer(2, len, ctx.sampleRate);
    let seed = 7; const rnd = () => (seed = (seed * 16807) % 2147483647) / 2147483647;
    for (let ch = 0; ch < 2; ch++) {
      const d = ir.getChannelData(ch); let lp = 0;
      for (let i = 0; i < len; i++) {
        const t = i / ctx.sampleRate;
        lp += (rnd() * 2 - 1 - lp) * (0.5 - 0.4 * Math.min(1, t / seconds));
        d[i] = (t < 0.02 ? 0 : lp) * Math.exp(-t * 6.9 / (seconds * 0.85));
      }
    }
    const cv = ctx.createConvolver(); cv.buffer = ir; return cv;
  }
  function buildGraph(ctx) {
    const master = ctx.createGain(); master.gain.value = 0.9;
    const comp = ctx.createDynamicsCompressor();
    comp.threshold.value = -18; comp.ratio.value = 2; comp.attack.value = 0.01; comp.release.value = 0.25; comp.knee.value = 8;
    const limiter = ctx.createDynamicsCompressor();
    limiter.threshold.value = -3; limiter.ratio.value = 20; limiter.attack.value = 0.002; limiter.release.value = 0.1; limiter.knee.value = 0;
    const rev = makeReverb(ctx), revIn = ctx.createGain(); revIn.gain.value = 0.35;
    const dry = ctx.createGain();
    const eq = ctx.createBiquadFilter(); eq.type = 'peaking'; eq.frequency.value = 320; eq.Q.value = 0.8; eq.gain.value = -2.5;
    const air = ctx.createBiquadFilter(); air.type = 'highshelf'; air.frequency.value = 7000; air.gain.value = 2;
    dry.connect(eq); revIn.connect(rev); rev.connect(eq); eq.connect(air); air.connect(comp); comp.connect(limiter); limiter.connect(master); master.connect(ctx.destination);
    return { dry, revIn, master };
  }
  // 録音の長さより長く伸ばす音は、持続部分からずらして重ね直す（ループ再生を使わない：Safari のMP3の無音対策）
  /* 歌い手の音の高さの基準（ピアノの鍵盤からのずれ、±半音の半分まで）。楽団もこの高さで鳴らし、
     鼻歌と重ねたときに音がにごらない（＝調が変わったように聞こえない）ようにする */
  const TUNE = { rate: 1 };
  function voice(ctx, g, e, t0, sources) {
    const regs = pickRegions(e.inst, e.m, e.v);
    regs.forEach(r => {
      const buf = cache[r.f]; if (!buf) return;
      const rate = PERC.includes(e.inst) ? 1 : Math.pow(2, (e.m - r.c) / 12) * TUNE.rate;
      const peak = r.g * LEVEL[e.inst] * Math.pow(e.v, 1.5) * (regs.length > 1 ? 1 / Math.sqrt(regs.length) : 1) * (e.lead ? 1.9 : 1);
      const st = t0 + e.t, a = Math.max(0.002, e.a), end = st + e.d;
      const out = ctx.createGain(); out.gain.value = 1;
      if (e.env) { out.gain.setValueAtTime(e.env[0][1], st); e.env.forEach(([f, v]) => out.gain.linearRampToValueAtTime(v, st + f * e.d)); }
      const pan = ctx.createStereoPanner ? ctx.createStereoPanner() : null;
      if (pan) { pan.pan.value = e.lead ? (PAN[e.inst] || 0) * 0.3 : (PAN[e.inst] || 0); out.connect(pan); pan.connect(g.oDry || g.dry); } else out.connect(g.oDry || g.dry);
      const send = ctx.createGain(); send.gain.value = (FAMILY[e.inst] === 'perc' ? 0.6 : FAMILY[e.inst] === 'choir' ? 1.2 : 0.9) * (e.lead ? 0.6 : 1);
      (pan || out).connect(send); send.connect(g.oRev || g.revIn);
      const usable = buf.duration / rate;            // 実時間で鳴らせる長さ
      const need = e.d + e.r * 2 + 0.1;
      const segs = [];
      if (PERC.includes(e.inst) || need <= usable - 0.05) segs.push({ s: st, off: 0, len: Math.min(usable, need) });
      else {
        const XF = 0.6, sustainOff = Math.min(1.4, usable * 0.35), body = usable - sustainOff;
        let t = st, off = 0, len = usable;
        while (t < st + need && segs.length < 14) {
          segs.push({ s: t, off, len });
          if (body - XF < 0.25) break;
          t += len - XF; off = sustainOff; len = body;
        }
      }
      segs.forEach((sg, k) => {
        const src = ctx.createBufferSource(); src.buffer = buf; src.playbackRate.value = rate;
        const amp = ctx.createGain(); src.connect(amp); amp.connect(out);
        const XF = 0.6, s0 = sg.s;
        if (k === 0) { amp.gain.setValueAtTime(0, s0); amp.gain.linearRampToValueAtTime(peak, s0 + a); }
        else { amp.gain.setValueAtTime(0, s0); amp.gain.linearRampToValueAtTime(peak, s0 + XF); }
        const segEnd = s0 + sg.len;
        if (k < segs.length - 1) { amp.gain.setValueAtTime(peak, Math.max(s0 + XF, segEnd - XF)); amp.gain.linearRampToValueAtTime(0, segEnd); }
        else { amp.gain.setValueAtTime(peak, Math.max(s0 + a, Math.min(end, segEnd - 0.05))); amp.gain.setTargetAtTime(0, Math.max(s0 + a, Math.min(end, segEnd - 0.05)), e.r / 3); }
        src.start(Math.max(ctx.currentTime, s0), sg.off * rate, Math.max(0.05, sg.len * rate));
        sources && sources.push(src);
      });
    });
  }

  /* ===== チップチューン（ファミコン風） =====
     楽団の譜面（ev）を、昔のゲーム機の4つの音に置きかえる：
       主旋律 → 四角い音（細め）＋やまびこ／和音 → 速いアルペジオ（分散和音）／低音 → 三角の音／打楽器 → ノイズ
     録音の音源は使わず、その場で波形を作って鳴らす */
  function chipify(ev, notes = null, INTRO = 0) {
    const near = (m, lo, hi) => { while (m < lo) m += 12; while (m > hi) m -= 12; return m; };
    const isLow = e => FAMILY[e.inst] === 'low' || FAMILY[e.inst] === 'lowbrass';
    // 主旋律：同じ瞬間に重ねている楽器は1つにまとめ、高さは 64〜86 に寄せる。1つの音しか鳴らない
    const lm = [];
    ev.filter(e => e.lead || e.fillMel).sort((a, b) => a.t - b.t).forEach(e => { const o = lm[lm.length - 1]; if (o && e.t - o.t0 < 0.04) { if (e.m < o.e.m) o.e = e; } else lm.push({ t0: e.t, e }); });
    const lead = lm.map(o => o.e).map(e => ({ m: near(e.m, 58, 76), t: e.t, d: e.d, v: e.v, fill: !!e.fillMel }));
    // オクターブは前の音から一番近い所を選ぶ（旋律の形を崩さない。高さは 55〜79 に収める）
    lead.forEach(x => { x.src = x.m; });
    // 鼻歌の音と同じ瞬間の音は、鼻歌の高さ＋決まったオクターブで鳴らす（楽器の音域の都合で入ったオクターブの跳びを消す）
    if (notes && notes.length) {
      const med = notes.map(x => x.m).sort((a, b) => a - b)[notes.length >> 1], k = Math.ceil((60 - med) / 12) * 12;
      lead.forEach(x => { const h = notes.find(y => Math.abs(y.t + INTRO - x.t) < 0.03); if (h) { x.src = h.m + k; x.hum = true; } });
    }
    lead.forEach((x, i) => { if (x.hum) { x.m = x.src; return; } if (!i) return; const p = lead[i - 1]; let d = x.src - p.src; while (d >= 12) d -= 12; while (d <= -12) d += 12; let m = p.m + d; while (m > 79) m -= 12; while (m < 55) m += 12; x.m = m; });
    lead.forEach((x, i) => { const n = lead[i + 1]; if (n && x.t + x.d > n.t - 0.01) x.d = Math.max(0.04, n.t - x.t - 0.01); });
    // 低音：同じ瞬間なら一番低い音。高さは 36〜55
    const bm = new Map();
    ev.filter(e => isLow(e) && !e.lead).forEach(e => { const k = Math.round(e.t * 40); const o = bm.get(k); if (!o || e.m < o.m) bm.set(k, e); });
    const bass = [...bm.values()].sort((a, b) => a.t - b.t).map(e => ({ m: near(e.m, 36, 55), t: e.t, d: e.d, v: e.v }));
    bass.forEach((x, i) => { const n = bass[i + 1]; if (n && x.t + x.d > n.t - 0.01) x.d = Math.max(0.04, n.t - x.t - 0.01); });
    // 和音：鳴っている音の種類（ドレミの名前）を区間ごとに集め、速いアルペジオにする
    const hv = ev.filter(e => !e.lead && !e.fillMel && !isLow(e) && FAMILY[e.inst] !== 'perc');
    const cut = new Set(); hv.forEach(e => { cut.add(Math.round(e.t * 100) / 100); cut.add(Math.round((e.t + e.d) * 100) / 100); });
    const ts = [...cut].sort((a, b) => a - b), arp = [];
    for (let i = 0; i < ts.length - 1; i++) {
      const a = ts[i], b = ts[i + 1]; if (b - a < 0.03) continue;
      const on = hv.filter(e => e.t < b - 0.005 && e.t + e.d > a + 0.005); if (!on.length) continue;
      const pcs = [...new Set(on.map(e => ((e.m % 12) + 12) % 12))];
      const ms = pcs.map(pc => near(60 + pc, 57, 68)).sort((x, y) => x - y).slice(0, 4);
      const v = Math.max(...on.map(e => e.v)), last = arp[arp.length - 1];
      if (last && Math.abs(last.t + last.d - a) < 0.01 && last.ms.join() === ms.join() && Math.abs(last.v - v) < 0.15) last.d = b - last.t;
      else arp.push({ ms, t: a, d: b - a, v });
    }
    // 打楽器
    const KIND = { bdf: 'kick', bdp: 'kick', sn: 'snare', cym: 'crash', roll: 'roll', tam: 'boom', tmp: 'tom' };
    const drums = ev.filter(e => KIND[e.inst]).map(e => ({ k: KIND[e.inst], m: e.m, t: e.t, d: e.d, v: e.v }));
    return { lead, bass, arp, drums };
  }
  function chipWaves(ctx) {
    if (ctx.__chip) return ctx.__chip;
    const pulse = duty => { const N = 48, re = new Float32Array(N), im = new Float32Array(N);
      for (let n = 1; n < N; n++) { re[n] = Math.sin(2 * Math.PI * n * duty) / (n * Math.PI); im[n] = (1 - Math.cos(2 * Math.PI * n * duty)) / (n * Math.PI); }
      return ctx.createPeriodicWave(re, im); };
    // ノイズ：昔のゲーム機と同じ「ずれる数の並び」で作る、ざらっとした雑音（2秒）
    const len = ctx.sampleRate * 2, nb = ctx.createBuffer(1, len, ctx.sampleRate), d = nb.getChannelData(0);
    let r = 1, hold = 0, v = 1; const step = Math.max(1, Math.round(ctx.sampleRate / 22000));
    for (let i = 0; i < len; i++) { if (hold-- <= 0) { const bit = (r ^ (r >> 1)) & 1; r = (r >> 1) | (bit << 14); v = (r & 1) ? 1 : -1; hold = step; } d[i] = v; }
    // 三角の音：ファミコンと同じ16段の階段（少しざらつく）
    // 階段の形をそのまま積分して倍音を求める（正しい計算）
    const N = 64, re = new Float32Array(N), im = new Float32Array(N), tri = new Float32Array(32);
    for (let i = 0; i < 32; i++) tri[i] = (i < 16 ? i : 31 - i) / 7.5 - 1;
    for (let n = 1; n < N; n++) { let a = 0, b = 0; const w = 2 * Math.PI * n;
      for (let i = 0; i < 32; i++) { const t1 = i / 32, t2 = (i + 1) / 32; a += tri[i] * (Math.sin(w * t2) - Math.sin(w * t1)) / w; b += tri[i] * (Math.cos(w * t1) - Math.cos(w * t2)) / w; }
      re[n] = 2 * a; im[n] = 2 * b; }
    return (ctx.__chip = { p12: pulse(0.125), p25: pulse(0.25), p50: pulse(0.5), tri: ctx.createPeriodicWave(re, im), noise: nb });
  }
  const hz = m => 440 * Math.pow(2, (m - 69) / 12) * TUNE.rate;
  function chipPlay(ctx, g, C, t0, sources) {
    const W = chipWaves(ctx), now = ctx.currentTime, only = chipPlay.only || null;
    if (only) C = { lead: only.includes('lead') ? C.lead : [], arp: only.includes('arp') ? C.arp : [], bass: only.includes('bass') ? C.bass : [], drums: only.includes('drums') ? C.drums : [] };
    const bus = ctx.createGain(); bus.gain.value = chipPlay.gain || 0.65; bus.connect(g.oDry || g.dry);
    const rs = ctx.createGain(); rs.gain.value = 0.12; bus.connect(rs); rs.connect(g.oRev || g.revIn);   // 残響はほんの少し
    const start = (n, at, stop) => { n.start(Math.max(now, at)); n.stop(Math.max(now, stop) + 0.05); sources && sources.push(n); };
    const osc = (wave, f, at) => { const o = ctx.createOscillator(); o.setPeriodicWave(wave); o.frequency.setValueAtTime(f, Math.max(now, at)); return o; };
    // 主旋律（音量はゲーム機らしく大まかな段階で）＋やまびこ
    const L = ctx.createGain(); L.gain.value = 1; const lsoft = ctx.createBiquadFilter(); lsoft.type = 'lowpass'; lsoft.frequency.value = 4500; lsoft.Q.value = 0.5; L.connect(lsoft); lsoft.connect(bus);
    const echo = ctx.createDelay(1); echo.delayTime.value = 0.19; const eg = ctx.createGain(); eg.gain.value = 0.28;
    const lp = ctx.createBiquadFilter(); lp.type = 'lowpass'; lp.frequency.value = 3500;
    L.connect(echo); echo.connect(lp); lp.connect(eg); eg.connect(bus); eg.connect(echo);
    C.lead.forEach(x => {
      const at = t0 + x.t, end = at + x.d, vol = (Math.round(x.v * 8) / 8) * (x.fill ? 0.2 : 0.26);
      const o = osc(x.fill ? W.p25 : W.p50, hz(x.m), at), a = ctx.createGain();
      a.gain.setValueAtTime(0, at); a.gain.linearRampToValueAtTime(vol, at + 0.004);
      a.gain.setTargetAtTime(vol * 0.7, at + 0.02, 0.12);
      a.gain.setValueAtTime(vol * 0.7, Math.max(at + 0.03, end - 0.02)); a.gain.linearRampToValueAtTime(0, end + 0.03);
      if (x.d > 0.45) {   // 長い音はあとから少しゆらす
        const lfo = ctx.createOscillator(), ld = ctx.createGain(); lfo.frequency.value = 6;
        ld.gain.setValueAtTime(0, at); ld.gain.linearRampToValueAtTime(0, at + 0.25); ld.gain.linearRampToValueAtTime(hz(x.m) * 0.012, at + 0.5);
        lfo.connect(ld); ld.connect(o.frequency); start(lfo, at, end);
      }
      o.connect(a); a.connect(L); start(o, at, end + 0.04);
    });
    // 和音：分散和音（1音 3/60秒）。伴奏なので高い倍音は削って奥に置く
    const asoft = ctx.createBiquadFilter(); asoft.type = 'lowpass'; asoft.frequency.value = 2800; asoft.Q.value = 0.5; asoft.connect(bus);
    C.arp.forEach(x => {
      const at = t0 + x.t, end = at + x.d, vol = (0.035 + 0.05 * x.v), step = 0.05;
      const o = osc(W.p25, hz(x.ms[0]), at), a = ctx.createGain();
      for (let k = 0, t = at; t < end; k++, t += step) o.frequency.setValueAtTime(hz(x.ms[k % x.ms.length]), Math.max(now, t));
      a.gain.setValueAtTime(0, at); a.gain.linearRampToValueAtTime(vol, at + 0.004);
      a.gain.setTargetAtTime(vol * 0.55, at + 0.01, 0.4);
      a.gain.setValueAtTime(vol * 0.55, Math.max(at + 0.02, end - 0.015)); a.gain.linearRampToValueAtTime(0, end);
      o.connect(a); a.connect(asoft); start(o, at, end);
    });
    // 低音：三角の音（音量は変えられない楽器なので一定。切れ目だけ作る）
    C.bass.forEach(x => {
      const at = t0 + x.t, end = at + Math.max(0.06, x.d - 0.03), o = osc(W.tri, hz(x.m), at), a = ctx.createGain();
      a.gain.setValueAtTime(0, at); a.gain.linearRampToValueAtTime(0.32, at + 0.003);
      a.gain.setValueAtTime(0.32, end - 0.006); a.gain.linearRampToValueAtTime(0, end);
      o.connect(a); a.connect(bus); start(o, at, end);
    });
    // 打楽器
    const noise = (at, dur, vol, hp, lpf, rate = 1) => {
      const s = ctx.createBufferSource(); s.buffer = W.noise; s.playbackRate.value = rate;
      const f1 = ctx.createBiquadFilter(); f1.type = 'highpass'; f1.frequency.value = hp;
      const f2 = ctx.createBiquadFilter(); f2.type = 'lowpass'; f2.frequency.value = lpf;
      const a = ctx.createGain(); a.gain.setValueAtTime(vol, Math.max(now, at)); a.gain.exponentialRampToValueAtTime(0.001, Math.max(now, at) + dur);
      s.connect(f1); f1.connect(f2); f2.connect(a); a.connect(bus); start(s, at, at + dur);
    };
    const sweep = (at, f0, f1, dur, vol) => {
      const o = osc(W.tri, f0, at), a = ctx.createGain();
      o.frequency.exponentialRampToValueAtTime(f1, Math.max(now, at) + dur);
      a.gain.setValueAtTime(vol, Math.max(now, at)); a.gain.linearRampToValueAtTime(0, Math.max(now, at) + dur);
      o.connect(a); a.connect(bus); start(o, at, at + dur);
    };
    C.drums.forEach(x => {
      const at = t0 + x.t, v = x.v;
      if (x.k === 'kick') { sweep(at, 180, 45, 0.13, 0.55 * v); noise(at, 0.025, 0.25 * v, 200, 4000); }
      else if (x.k === 'snare') { noise(at, 0.14, 0.3 * v, 1500, 9000); sweep(at, 260, 140, 0.05, 0.25 * v); }
      else if (x.k === 'crash') noise(at, Math.min(1.6, 0.4 + x.d * 0.4), 0.22 * v, 5000, 14000);
      else if (x.k === 'boom') noise(at, 1.8, 0.25 * v, 60, 700, 0.3);
      else if (x.k === 'roll') { for (let t = 0; t < x.d; t += 0.06) noise(at + t, 0.05, 0.12 * v * (0.4 + 0.6 * t / Math.max(0.1, x.d)), 2500, 9000); }
      else if (x.k === 'tom') sweep(at, hz(near12(x.m)), hz(near12(x.m)) * 0.6, 0.18, 0.5 * v);
    });
  }
  const near12 = m => { while (m < 45) m += 12; while (m > 57) m -= 12; return m; };
  function playEv(ctx, g, song, t0, sources) {
    TUNE.rate = Math.pow(2, (song.tune || 0) / 12);
    if (song.chip) chipPlay(ctx, g, song.chip, t0, sources);
    else song.ev.forEach(e => voice(ctx, g, e, t0, sources));
  }
  function schedule(ctx, song, t0, humBuf, humGain, sources) {
    const g = buildGraph(ctx);
    // 楽団の音量の自動調整（ミックスのフェーダー操作に当たる）：静かすぎる場面を持ち上げる。鼻歌には かけない
    g.oDry = ctx.createGain(); g.oRev = ctx.createGain(); g.oDry.connect(g.dry); g.oRev.connect(g.revIn);
    if (song.ride && song.ride.length) [g.oDry, g.oRev].forEach(n => {
      n.gain.setValueAtTime(song.ride[0][1], t0);
      song.ride.forEach(([t, v]) => n.gain.linearRampToValueAtTime(v, t0 + t));
    });
    playEv(ctx, g, song, t0, sources);
    if (humBuf) {
      const hp = ctx.createBiquadFilter(); hp.type = 'highpass'; hp.frequency.value = 120;
      hp.connect(humGain); humGain.connect(g.dry);        // 鼻歌もリミッターを通す（音割れ防止）
      const hs = ctx.createGain(); hs.gain.value = 0.5; humGain.connect(hs); hs.connect(g.revIn);
      if (!song.humSeg) {
        const src = ctx.createBufferSource(); src.buffer = humBuf; src.connect(hp);
        src.start(t0 + song.INTRO); sources && sources.push(src);
      } else song.humSeg.forEach(sg => {
        const src = ctx.createBufferSource(); src.buffer = humBuf; src.playbackRate.value = sg.rate;
        const a = ctx.createGain(); src.connect(a); a.connect(hp);
        const at = t0 + song.INTRO + sg.at, len = sg.dur / sg.rate;
        a.gain.setValueAtTime(0, at); a.gain.linearRampToValueAtTime(1, at + (sg.fade || 0.02));
        a.gain.setValueAtTime(1, at + Math.max(0.03, len - 0.03)); a.gain.linearRampToValueAtTime(0, at + len);
        src.start(Math.max(ctx.currentTime, at), sg.src, sg.dur); sources && sources.push(src);
      });
    }
    return g;
  }
  /* 仕上がりの音量の流れを実際に鳴らして測り（スマホのスピーカーで聞こえる帯域＝350Hz以上）、
     静かすぎる場面を持ち上げる曲線を作る。盛り上がりの差は残す（差を約45%に縮める）。最大+12dB、下げることはしない */
  async function measureRide(song) {
    const sr = 8000, len = Math.ceil((song.total + 0.5) * sr);
    const off = new OfflineAudioContext(1, len, sr);
    const hp = off.createBiquadFilter(); hp.type = 'highpass'; hp.frequency.value = 350; hp.Q.value = 0.7;
    const hp2 = off.createBiquadFilter(); hp2.type = 'highpass'; hp2.frequency.value = 350; hp2.Q.value = 0.7;
    hp.connect(hp2); hp2.connect(off.destination);
    const sink = off.createGain(); sink.gain.value = 0;               // 残響は測らない
    sink.connect(off.destination);
    playEv(off, { dry: hp, revIn: sink }, song, 0, null);
    const x = (await off.startRendering()).getChannelData(0);
    const W = sr / 2, nW = Math.floor(x.length / W), dB = [];
    for (let k = 0; k < nW; k++) { let e = 0; for (let i = k * W; i < (k + 1) * W; i++) e += x[i] * x[i]; dB.push(10 * Math.log10(e / W + 1e-12)); }
    // 2.5秒のなめらかな平均（音のない所は数えない）
    const sm = dB.map((_, k) => { let s1 = 0, c = 0; for (let j = k - 2; j <= k + 2; j++) if (j >= 0 && j < nW && dB[j] > -90) { s1 += dB[j]; c++; } return c ? s1 / c : -100; });
    const live = sm.filter(v => v > -90); if (!live.length) return [];
    const top = live.slice().sort((a, b) => b - a)[Math.floor(live.length * 0.1)];   // 盛り上がりの音量（上位10%）
    const g = sm.map((v, k) => {
      if (v <= -90) return 0;
      const want = top - (top - v) * 0.45;                    // 差を45%に（盛り上がりの差は残す）
      return clamp(want - v, 0, 12);
    });
    // 急な変化を避ける（持ち上げは前もってゆっくり、下げも1.5秒かけて）
    for (let k = 1; k < nW; k++) g[k] = Math.max(g[k], g[k - 1] - 1.5);
    for (let k = nW - 2; k >= 0; k--) g[k] = Math.max(g[k], g[k + 1] - 1.5);
    return g.map((v, k) => [k * 0.5 + 0.25, Math.pow(10, v / 20)]);
  }
  async function renderOffline(song, humBuf, humOn) {
    const sr = 44100, ctx = new OfflineAudioContext(2, Math.ceil(song.total * sr), sr);
    const hg = ctx.createGain(); hg.gain.value = humOn ? 0.9 : 0;
    schedule(ctx, song, 0.05, humBuf, hg, null);
    return ctx.startRendering();
  }
  function wavBlob(buf) {
    const ch = buf.numberOfChannels, n = buf.length, sr = buf.sampleRate, dv = new DataView(new ArrayBuffer(44 + n * ch * 2));
    const W = (o, s) => [...s].forEach((c, i) => dv.setUint8(o + i, c.charCodeAt(0)));
    W(0, 'RIFF'); dv.setUint32(4, 36 + n * ch * 2, true); W(8, 'WAVE'); W(12, 'fmt '); dv.setUint32(16, 16, true);
    dv.setUint16(20, 1, true); dv.setUint16(22, ch, true); dv.setUint32(24, sr, true); dv.setUint32(28, sr * ch * 2, true);
    dv.setUint16(32, ch * 2, true); dv.setUint16(34, 16, true); W(36, 'data'); dv.setUint32(40, n * ch * 2, true);
    const data = [...Array(ch)].map((_, c) => buf.getChannelData(c));
    let o = 44; for (let i = 0; i < n; i++) for (let c = 0; c < ch; c++) { dv.setInt16(o, clamp(data[c][i], -1, 1) * 32767, true); o += 2; }
    return new Blob([dv], { type: 'audio/wav' });
  }

  /* ================= 10. 楽譜化：揺れを追う拍 ＋ 拍ごとに書きやすい細かさを選ぶ ================= */
  function notate(notes, drumOn = null, opts = {}) {
    let bpb = opts.meter || 4;                  // 1小節の拍数（2・3・4）。0や未指定は4として計算し、あとで提案する
    const on = notes.map(x => x.t);
    // ボイパがあれば、その打音を拍の手がかりとして強めに使う（歌の出だしより拍に正確なため）
    const W = notes.map(() => 1);
    if (drumOn) drumOn.forEach(h => { on.push(h.t); W.push(h.type === 'hat' ? 1.5 : 3); });
    // (a) 全体のテンポと位置
    let best = null;
    const grid = opts.grid;                     // クリックを聞きながら録音した場合：テンポと1拍目の時刻が分かっている
    if (grid) {
      // 録音の始まりの時刻のずれ（数十ミリ秒）だけ、音の出だしに合わせて微調整する
      /* 録音の始まりの時刻はスマホによって0.1〜0.3秒ほどずれることがある。半拍ぶんまで探し、
         「拍の表」に音が一番よく乗る位置を選ぶ（8分の裏に合わせてしまうと、全部の音が半拍ずれて読まれる） */
      const b = 60 / grid.bpm, e8 = b / 2, fit = (ph, P, w) => { let s = 0; on.forEach((t, i) => { const dv = Math.abs(((t - ph + P / 2) % P + P) % P - P / 2); s += W[i] * Math.exp(-((dv / w) ** 2)); }); return s; };
      for (let ph = grid.t0 - b / 2; ph <= grid.t0 + b / 2; ph += 0.004) {
        const s = fit(ph, e8, 0.05) + fit(ph, b, 0.06) - Math.abs(ph - grid.t0) * 2;
        if (!best || s > best.s) best = { s, bpm: grid.bpm, ph };
      }
    } else for (let bpm = opts.bpmLo || 55; bpm <= (opts.bpmHi || 180); bpm += 1) {
      const b = 60 / bpm, e8 = b / 2;
      for (let ph = 0; ph < e8; ph += e8 / 12) {
        let s = 0; on.forEach((t, i) => { const dv = Math.abs(((t - ph + e8 / 2) % e8 + e8) % e8 - e8 / 2); s += W[i] * Math.exp(-((dv / 0.05) ** 2)); });
        s -= Math.abs(Math.log2(bpm / 100)) * 0.3 * on.length;     // 極端に速い・遅いテンポは選びにくく
        if (!best || s > best.s) best = { s, bpm, ph };
      }
    }
    /* 上の探し方は8分音符の間隔で見ているので、「拍の表」と「拍の裏」の区別がつかない。
       以前はここで、録音の頭からの時刻しだいでどちらかに決まっていた（頭の無音の長さで拍子の読みが変わる原因）。
       4分音符の間隔で比べ直し、音（とボイパ）がよく乗る方を「拍の表」にする */
    if (!grid) {      // 位置を細かく詰め直す（粗い刻みのせいで、録音の頭の時刻しだいで結果が揺れないように）
      const e8 = 30 / best.bpm; let bp = best.ph, bs = -Infinity;
      for (let ph = best.ph - e8 / 12; ph <= best.ph + e8 / 12; ph += e8 / 120) { let s = 0; on.forEach((t, i) => { const dv = Math.abs(((t - ph + e8 / 2) % e8 + e8) % e8 - e8 / 2); s += W[i] * Math.exp(-((dv / 0.05) ** 2)); }); if (s > bs) { bs = s; bp = ph; } }
      best.ph = bp;
    }
    if (!grid) {
      const b = 60 / best.bpm, qs = ph => { let s = 0; on.forEach((t, i) => { const dv = Math.abs(((t - ph + b / 2) % b + b) % b - b / 2); s += W[i] * Math.exp(-((dv / 0.06) ** 2)); }); return s; };
      if (qs(best.ph + b / 2) > qs(best.ph)) best.ph += b / 2;
    }
    // (b) 拍の位置を、近くの音の出だしに少しずつ引き寄せて揺れを追う（テンポ地図）
    const T0 = 60 / best.bpm, first = Math.min(...on), last = Math.max(...on) + notes[notes.length - 1].d;
    let bt = []; for (let t = best.ph + Math.floor((first - best.ph) / T0) * T0; t <= last + T0; t += T0) bt.push(t);
    for (let it = 0; it < (grid ? 0 : 4); it++) {       // クリックあり：拍は動かさない
      const shift = bt.map(b => {
        let w = 0, s = 0;
        on.forEach((t, i) => { const d = t - b; if (Math.abs(d) < T0 * 0.3) { const ww = W[i] * Math.exp(-((d / (T0 * 0.15)) ** 2)); w += ww; s += ww * d; } });
        return w > 0.3 ? s / w * 0.5 : 0;
      });
      bt = bt.map((b, i) => b + (shift[Math.max(0, i - 1)] + 2 * shift[i] + shift[Math.min(shift.length - 1, i + 1)]) / 4);
      for (let i = 1; i < bt.length; i++) bt[i] = clamp(bt[i], bt[i - 1] + T0 * 0.8, bt[i - 1] + T0 * 1.25);
    }
    const tob = t => {                      // 秒 → 拍（小数）
      if (t <= bt[0]) return (t - bt[0]) / T0;
      for (let i = 1; i < bt.length; i++) if (t < bt[i]) return i - 1 + (t - bt[i - 1]) / (bt[i] - bt[i - 1]);
      return bt.length - 1 + (t - bt[bt.length - 1]) / T0;
    };
    // (c) リズム：音の出だしを拍の格子（16分音符と3連符）の上に置く。
    //   1音ずつ近い所に置くのではなく、「歌ったタイミングとのずれ」「拍の中の位置の自然さ（表拍＞8分の裏＞16分＞3連）」
    //   「前の音からの間隔の自然さ（1拍・半拍・2拍・付点…がよくある）」をまとめて見て、並び全体で一番もっともらしいものを選ぶ（動的計画法）。
    //   （楽譜らしさのモデルを入れると採譜の精度が大きく上がり、特にリズムの制約が効くという研究：西鍬ら ISMIR 2017）
    const raw = notes.map(x => tob(x.t));
    // クリックを聞きながら歌った場合は、歌ったタイミングをより信じる（よくあるリズムへ寄せる力を弱める）
    const RC = notate.cfg || Object.assign(grid ? { sig: 0.2, wPos: 0.6, wIoi: 1 } : { sig: 0.2, wPos: 1, wIoi: 2 }, notate.ioi != null ? { wIoi: notate.ioi, wPos: notate.ioi / 2 } : {});   // 調整パネルから変えられる
    const FR = [[0, 0, 1], [0.5, 0.15, 2], [0.25, 0.45, 4], [0.75, 0.45, 4], [1 / 3, 0.6, 3], [2 / 3, 0.6, 3]];   // [拍の中の位置, 不自然さ, 分割]
    const IOI = [[1, 0], [0.5, 0.05], [2, 0.12], [1.5, 0.2], [0.25, 0.3], [3, 0.25], [4, 0.3], [0.75, 0.45], [2.5, 0.45], [1 / 3, 0.45], [2 / 3, 0.55], [3.5, 0.6], [1.25, 0.7], [1.75, 0.7]];
    const ioiCost = d => { let best = 1.0; IOI.forEach(([v, c]) => { if (Math.abs(d - v) < 1e-6) best = c; }); return d > 4 ? 0.3 : best; };
    const cands = raw.map(v => { const out = []; for (let k = Math.floor(v) - 1; k <= Math.floor(v) + 1; k++) FR.forEach(([f, pc, div]) => { const c = k + f; if (Math.abs(c - v) <= 0.45) out.push({ pos: c, pc, div }); }); return out; });
    const N = raw.length, cost = [], back = [];
    cost[0] = cands[0].map(c => ((raw[0] - c.pos) / RC.sig) ** 2 * 0.5 + RC.wPos * c.pc); back[0] = cands[0].map(() => -1);
    for (let i = 1; i < N; i++) {
      cost[i] = []; back[i] = [];
      cands[i].forEach((c, k) => {
        let best = Infinity, bj = -1;
        cands[i - 1].forEach((p, j) => { if (c.pos <= p.pos + 1e-6 || cost[i - 1][j] === Infinity) return; const v = cost[i - 1][j] + RC.wIoi * ioiCost(c.pos - p.pos); if (v < best) { best = v; bj = j; } });
        cost[i][k] = best === Infinity ? Infinity : best + ((raw[i] - c.pos) / RC.sig) ** 2 * 0.5 + RC.wPos * c.pc; back[i][k] = bj;
      });
    }
    const q = new Array(N);
    let kk = cost[N - 1].indexOf(Math.min(...cost[N - 1]));
    if (kk < 0 || cost[N - 1][kk] === Infinity) {
      // 念のため：並べられなかったときは、1音ずつ一番近い8分の位置へ
      raw.forEach((v, i) => { q[i] = { pos: Math.round(v * 2) / 2, div: 2 }; });
    } else for (let i = N - 1; i >= 0; i--) { const c = cands[i][kk]; q[i] = { pos: c.pos, div: c.div }; kk = back[i][kk]; }
    // 1つの拍の中に3連符と2・4分割が混ざったら、その拍は書きやすい方にそろえる（楽譜に書けるように）
    { const byBeat = {}; q.forEach((v, i) => { const bb = Math.floor(v.pos + 1e-6); (byBeat[bb] = byBeat[bb] || []).push(i); });
      Object.entries(byBeat).forEach(([bb, ids]) => {
        const has3 = ids.some(i => q[i].div === 3), has24 = ids.some(i => q[i].div === 2 || q[i].div === 4);
        if (has3 && has24) ids.forEach(i => { q[i].pos = +bb + Math.round((q[i].pos - bb) * 4) / 4; q[i].div = 4; });
        const d = Math.max(...ids.map(i => q[i].div)); ids.forEach(i => { q[i].div = d; });
      }); }
    for (let i = 1; i < q.length; i++) if (q[i].pos <= q[i - 1].pos) q[i].pos = q[i - 1].pos + 0.25;
    let start = Math.floor(q[0].pos);
    // 小節の頭を決める：長い音・低い音・強い音が1拍目に来る位置（足りない分は弱起＝前置き）。
    // ボイパがあれば「ドン」が1拍目（4拍子なら3拍目も）、「パン」が裏の拍に来る位置を強く優先
    const medM = median(notes.map(x => x.m));
    const noteBeat = i => Math.round(q[i].pos);
    const downScore = (off, B) => {
      let sc = 0;
      notes.forEach((x, i) => {
        if (Math.abs(q[i].pos - noteBeat(i)) > 0.01) return;
        const k = (((noteBeat(i) - off) % B) + B) % B;
        const len = Math.min(2, (i < notes.length - 1 ? q[i + 1].pos : q[i].pos + 1) - q[i].pos);
        const w = len + (x.m <= medM - 2 ? 0.6 : 0) + 0.4 * x.amp;
        if (k === 0) sc += w; else if (len >= 1.5) sc -= 0.4;
      });
      if (drumOn) drumOn.forEach(h => { const b = Math.round(tob(h.t) * 2) / 2; if (b % 1) return; const k = (((b - off) % B) + B) % B;
        if (h.type === 'kick') sc += k === 0 ? 4 : (B === 4 && k === 2) ? 2 : -0.6; else if (h.type === 'snare') sc += k === 0 ? -1 : 2.5; });
      return sc;
    };
    // 拍子の提案（おまかせ用）：繰り返しの長さと、1拍目に来る音の強さの両方で3拍子・4拍子を比べる
    const guess = (() => {
      const nB = Math.ceil(maxOf(q.map(v => v.pos))) + 1, P = [...Array(nB + 1)].map(() => new Float32Array(12));
      notes.forEach((x, i) => { const b = Math.floor(q[i].pos); if (b >= 0 && b < nB) P[b][pcOf(x.m)] += 1; });
      const cosv = (a, b) => { let d = 0, na = 0, nb = 0; for (let k = 0; k < 12; k++) { d += a[k] * b[k]; na += a[k] * a[k]; nb += b[k] * b[k]; } return na && nb ? d / Math.sqrt(na * nb) : 0; };
      const repAt = L => { let s1 = 0, c = 0; for (let b = 0; b + L < nB; b++) { s1 += cosv(P[b], P[b + L]); c++; } return c > 4 ? s1 / c : 0; };
      // 1拍目に重い音（長い・低い・強い）が集まる度合い。偶然なら 1/拍数 なので、拍数を掛けて比べる
      const lift = B => { let best = 0; for (let off = 0; off < B; off++) { let on1 = 0, all = 0;
        notes.forEach((x, i) => { if (Math.abs(q[i].pos - Math.round(q[i].pos)) > 0.01) return; const len = Math.min(2, (i < notes.length - 1 ? q[i + 1].pos : q[i].pos + 1) - q[i].pos);
          const w = len + (x.m <= medM - 2 ? 0.6 : 0) + 0.4 * x.amp; all += w; if ((((Math.round(q[i].pos) - off) % B) + B) % B === 0) on1 += w; });
        best = Math.max(best, all ? on1 / all * B : 0); } return best; };
      const a3 = lift(3), a4 = lift(4);
      // 一番はっきり繰り返す長さ（3の倍数だけ／4の倍数だけなら、その拍子の手がかり）
      let Lb = 6, rb = -1; for (let L = 6; L <= 40; L++) { const r = repAt(L); if (r > rb) { rb = r; Lb = L; } }
      const r3 = Lb % 3 === 0 && Lb % 4 !== 0 ? 0.3 : 0, r4 = Lb % 4 === 0 && Lb % 3 !== 0 ? 0.3 : 0;
      const v3 = a3 + r3, v4 = a4 + r4 + 0.05;                  // 迷ったら4拍子
      return { meter: v3 > v4 ? 3 : 4, sure: Math.abs(v3 - v4) > 0.2, v3, v4, Lb };
    })();
    if (!opts.meter) bpb = 4;
    if (grid) {
      // クリックの1拍目（カウントの後）が小節の頭。bt[0] が1拍目から何拍目かで、小節の位置を決める
      const k0 = Math.round((bt[0] - best.ph) / T0), barOff = (((-k0) % bpb) + bpb) % bpb;
      start = start - ((((start - barOff) % bpb) + bpb) % bpb);
    } else {
      let bs = -1e9, barOff = 0;
      for (let off = 0; off < bpb; off++) { const v = downScore(off, bpb); if (v > bs) { bs = v; barOff = off; } }
      start = start - ((((start - barOff) % bpb) + bpb) % bpb);
    }
    const beats = notes.map((x, i) => {
      const s = q[i].pos - start;
      const nextS = i < notes.length - 1 ? q[i + 1].pos - start : Infinity;
      let e = Math.round((tob(x.t + x.d) - start) * 4) / 4;
      if (nextS - e < (notate.gap ?? (grid ? 0.75 : 1.5))) e = nextS;         // 次の音まで1.5拍未満のすき間は詰める（息つぎで短く歌っても、楽譜ではつながった音）。クリックありなら休みは意図とみなし、0.75拍未満だけ詰める
      e = Math.min(e, nextS); if (e <= s) e = s + Math.min(0.25, nextS - s);
      return { s, e, div: q[i].div };
    });
    const map = notes.map((x, i) => [x.t, beats[i].s]);
    // 楽譜の拍 → 秒（揺れを追った拍の時刻。範囲外は平均の拍の長さで延長）
    const timeOf = sb => {
      const b = sb + start;
      if (b <= 0) return bt[0] + b * T0;
      if (b >= bt.length - 1) return bt[bt.length - 1] + (b - (bt.length - 1)) * T0;
      const i = Math.floor(b); return bt[i] + (bt[i + 1] - bt[i]) * (b - i);
    };
    const beatOf = t => tob(t) - start;
    return { bpm: grid ? grid.bpm : Math.round(60 / ((bt[bt.length - 1] - bt[0]) / (bt.length - 1))), grid: !!grid, bpb, guess, beats, map, start, timeOf, beatOf, T0 };
  }

  // 拍の区切りに沿って、書ける長さ（全・2分・4分・8分・16分・付点）に分ける
  const NOTE_VALUES = [[4, 'w'], [3, 'hd'], [2, 'h'], [1.5, 'qd'], [1, 'q'], [0.75, '8d'], [0.5, '8'], [0.25, '16']];
  function splitDuration(s, len, measureLen = 4) {
    const out = []; let pos = s, remain = len;
    while (remain > 1e-6) {
      const inBar = pos % measureLen, toBar = measureLen - inBar;
      let chunk = Math.min(remain, toBar);
      // 拍の頭からでない音は、次の拍頭（または2拍目の真ん中）で区切る
      if (inBar % 1 > 1e-6) chunk = Math.min(chunk, 1 - (inBar % 1));
      else if (measureLen === 4 && inBar % 2 > 1e-6 && chunk > 1) chunk = Math.min(chunk, 1);
      let v = NOTE_VALUES.find(([d]) => d <= chunk + 1e-6);
      if (!v) v = [chunk, '16'];
      out.push({ pos, len: v[0], code: v[1] });
      pos += v[0]; remain -= v[0];
    }
    return out;
  }
  // 小節ごとの音符・休符（3連符は区切りで別扱い）
  function measures(notes, nt, oct) {
    const B = nt.bpb || 4;
    const items = []; let cur = 0;
    notes.forEach((x, i) => {
      const { s, e, div } = nt.beats[i];
      if (s > cur + 1e-6) items.push({ rest: true, s: cur, e: s });
      items.push({ m: x.m + oct, s, e, idx: i, trip: div === 3 }); cur = e;
    });
    const total = Math.ceil((cur + 0.01) / B) * B;
    if (total > cur) items.push({ rest: true, s: cur, e: total });
    const bars = [];
    for (let b = 0; b < total; b += B) bars.push([]);
    items.forEach(it => {
      if (it.trip) {   // 3連符：1拍を3つに分ける。長さは 1/3 の倍数に丸める
        const L = Math.max(1, Math.round((it.e - it.s) * 3));
        const bar = Math.floor(it.s / B);
        bars[bar] && bars[bar].push({ ...it, pieces: [{ pos: it.s, len: L / 3, code: L >= 3 ? 'q' : L === 2 ? 'q' : '8', tripPart: true }] });
        return;
      }
      const pcs = splitDuration(it.s, it.e - it.s, B);
      pcs.forEach((p, k) => {
        const bar = Math.floor(p.pos / B + 1e-9);
        bars[bar] && bars[bar].push({ ...it, pieces: [p], tieNext: k < pcs.length - 1, tiePrev: k > 0 });
      });
    });
    return bars;
  }

  /* ================= 11. 書き出し：MIDI と MusicXML ================= */
  function midiBlob(song, bpm = 120) {
    const tpb = 480, sec2tick = s => Math.round(s * tpb * bpm / 60);
    const PROG = { vln: 48, vla: 48, vc: 42, cb: 43, hnp: 60, hnf: 60, tpt: 56, tbn: 57, tba: 58, cho: 52, tmp: 47 };
    const CHN = { vln: 0, vla: 1, vc: 2, cb: 3, hnp: 4, hnf: 4, tpt: 5, tbn: 6, tba: 7, cho: 8, tmp: 10 };
    const evs = [];
    Object.entries(CHN).forEach(([k, c]) => evs.push([0, [0xC0 | c, PROG[k]]]));
    song.ev.forEach(e => {
      let c = CHN[e.inst], m = e.m;
      if (c === undefined) { c = 9; m = { cym: 49, tam: 52, roll: 57, bdf: 36, bdp: 36 }[e.inst] || 36; }
      const v = clamp(Math.round(e.v * 127), 1, 127);
      evs.push([sec2tick(e.t), [0x90 | c, m, v]], [sec2tick(e.t + e.d), [0x80 | c, m, 0]]);
    });
    evs.sort((a, b) => a[0] - b[0] || (a[1][0] & 0xF0) - (b[1][0] & 0xF0));
    const bytes = []; let last = 0;
    const vlq = n => { const s = [n & 0x7F]; while ((n >>= 7)) s.unshift((n & 0x7F) | 0x80); return s; };
    const tempo = Math.round(60e6 / bpm);
    bytes.push(0, 0xFF, 0x51, 3, (tempo >> 16) & 255, (tempo >> 8) & 255, tempo & 255);
    evs.forEach(([t, m]) => { bytes.push(...vlq(t - last), ...m); last = t; });
    bytes.push(0, 0xFF, 0x2F, 0);
    const head = [0x4D, 0x54, 0x68, 0x64, 0, 0, 0, 6, 0, 0, 0, 1, (tpb >> 8) & 255, tpb & 255];
    const trk = [0x4D, 0x54, 0x72, 0x6B, (bytes.length >>> 24) & 255, (bytes.length >> 16) & 255, (bytes.length >> 8) & 255, bytes.length & 255];
    return new Blob([new Uint8Array([...head, ...trk, ...bytes])], { type: 'audio/midi' });
  }
  const FIFTHS = { major: [0, -5, 2, -3, 4, -1, 6, 1, -4, 3, -2, 5], minor: [-3, 4, -1, -6, 1, -4, 3, -2, 5, 0, -5, 2] };
  function spell(m, key) {        // 調号に合わせて ♯ か ♭ で書く
    const f = FIFTHS[key.mode][key.tonic], pc = pcOf(m), oct = Math.floor(m / 12) - 1;
    const sharp = [['c', 0], ['c', 1], ['d', 0], ['d', 1], ['e', 0], ['f', 0], ['f', 1], ['g', 0], ['g', 1], ['a', 0], ['a', 1], ['b', 0]];
    const flat = [['c', 0], ['d', -1], ['d', 0], ['e', -1], ['e', 0], ['f', 0], ['g', -1], ['g', 0], ['a', -1], ['a', 0], ['b', -1], ['b', 0]];
    const [st, al] = (f < 0 ? flat : sharp)[pc];
    return { step: st, alter: al, oct: st === 'c' && al === -1 ? oct : oct };
  }
  function musicXml(notes, nt, spans, key, title) {
    const BX = nt.bpb || 4;
    const DIV = 12, oct = fitOctave(notes, 62, 76);
    const bars = measures(notes, nt, oct);
    const typeOf = { w: ['whole', 0], hd: ['half', 1], h: ['half', 0], qd: ['quarter', 1], q: ['quarter', 0], '8d': ['eighth', 1], '8': ['eighth', 0], '16': ['16th', 0] };
    const fifths = FIFTHS[key.mode][key.tonic];
    const xmlBars = bars.map((bar, bi) => {
      let x = bi === 0 ? `<attributes><divisions>${DIV}</divisions><key><fifths>${fifths}</fifths><mode>${key.mode}</mode></key><time><beats>${nt.bpb || 4}</beats><beat-type>4</beat-type></time><clef><sign>G</sign><line>2</line></clef></attributes>` : '';
      spans.forEach(sp => {
        const idx = notes.indexOf(sp.notes[0]); const sb = nt.beats[idx].s;
        if (sb >= bi * BX && sb < bi * BX + BX) {
          const r = spell(sp.chord.root + 60, key); const lab = chordLabel(sp.chord, key);
          const kind = lab.includes('sus') ? 'suspended-fourth' : lab.includes('dim') ? 'diminished' : /m(?!aj)/.test(lab.slice(1)) ? 'minor' : 'major';
          x += `<harmony><root><root-step>${r.step.toUpperCase()}</root-step>${r.alter ? `<root-alter>${r.alter}</root-alter>` : ''}</root><kind>${kind}</kind><offset>${Math.round((sb - bi * BX) * DIV)}</offset></harmony>`;
        }
      });
      let pos = bi * BX;
      bar.sort((a, b) => a.pieces[0].pos - b.pieces[0].pos).forEach(it => {
        const p = it.pieces[0];
        if (p.pos > pos + 1e-6) { x += `<note><rest/><duration>${Math.round((p.pos - pos) * DIV)}</duration></note>`; }
        const dur = Math.round(p.len * DIV), [ty, dot] = it.trip ? ['eighth', 0] : typeOf[p.code] || ['quarter', 0];
        if (it.rest) x += `<note><rest/><duration>${dur}</duration><type>${ty}</type>${dot ? '<dot/>' : ''}</note>`;
        else {
          const sp = spell(it.m, key);
          x += `<note><pitch><step>${sp.step.toUpperCase()}</step>${sp.alter ? `<alter>${sp.alter}</alter>` : ''}<octave>${sp.oct}</octave></pitch><duration>${dur}</duration>${it.tiePrev ? '<tie type="stop"/>' : ''}${it.tieNext ? '<tie type="start"/>' : ''}<type>${ty}</type>${dot ? '<dot/>' : ''}${it.trip ? '<time-modification><actual-notes>3</actual-notes><normal-notes>2</normal-notes></time-modification>' : ''}${(it.tiePrev || it.tieNext) ? `<notations>${it.tiePrev ? '<tied type="stop"/>' : ''}${it.tieNext ? '<tied type="start"/>' : ''}</notations>` : ''}</note>`;
        }
        pos = p.pos + p.len;
      });
      if (pos < bi * BX + BX - 1e-6) x += `<note><rest/><duration>${Math.round((bi * BX + BX - pos) * DIV)}</duration></note>`;
      return `<measure number="${bi + 1}">${x}</measure>`;
    });
    const s = `<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE score-partwise PUBLIC "-//Recordare//DTD MusicXML 3.1 Partwise//EN" "http://www.musicxml.org/dtds/partwise.dtd">
<score-partwise version="3.1"><work><work-title>${title}</work-title></work><part-list><score-part id="P1"><part-name>主旋律</part-name></score-part></part-list><part id="P1">${xmlBars.join('')}</part></score-partwise>`;
    return new Blob([s], { type: 'application/vnd.recordare.musicxml+xml' });
  }

    /* じっくり読み直し：拍子・テンポ・長調短調の組み合わせを何通りも試し、一番もっともらしい読み方を選ぶ。
     点数＝1拍目に重い音が来る度合い＋和音との合い方×2＋2小節単位の繰り返し×1.5−書きにくさ−調の外の音×2
     （正解の分かっている2曲で、3拍子の曲は3拍子・4拍子の曲は4拍子を選ぶことを確認。曲を増やして要検証） */
  async function deepRead(notes0, key0, opts = {}, onProgress = null) {
    const t0 = Date.now(), LIMIT = opts.limitMs || 18000;
    const amount = opts.amount ?? 0.5, drumOn = opts.drumOn || null;
    const meters = opts.meter ? [opts.meter] : [3, 4];
    const modes = opts.mode ? [opts.mode] : ['major', 'minor'];
    let tempos;
    if (opts.grid) tempos = [opts.grid.bpm];
    else {
      const base = applyCorrection(notes0.map(x => ({ ...x })), key0, 0, drumOn, { meter: 4 }).bpm;
      tempos = [...new Set([base, Math.round(base / 2), Math.round(base * 2), ...(drumOn && drumOn.length >= 6 ? [] : [Math.round(base * 1.5), Math.round(base / 1.5)])])].filter(b => b >= 55 && b <= 180);   // 倍・半分に加えて 3:2 の取り違えも試す（ボイパがあれば打音で拍がはっきりするので不要）
    }
    const base0 = tempos[0];
    const hyps = []; meters.forEach(m => tempos.forEach(b => modes.forEach(md => hyps.push({ meter: m, bpm: b, mode: md, r32: !opts.grid && Math.abs(Math.log2(b / base0 / 1.5)) < 0.05 || Math.abs(Math.log2(b * 1.5 / base0)) < 0.05 }))));
    /* 長調・短調それぞれで一番合う主音を使う（同じ主音のまま長調⇔短調にすると、音階の音が変わり、旋律の音まで変えてしまう。
       たいていは「平行調」＝同じ音を使う別の主音が正解。例：A#短調 ⇔ C#長調） */
    const keyFor = md => md === key0.mode ? key0 : (() => { const k = detectKey(notes0, md); return { tonic: k.tonic, mode: md }; })();
    const results = [];
    for (let h = 0; h < hyps.length; h++) {
      if (Date.now() - t0 > LIMIT) break;
      const hy = hyps[h], key = keyFor(hy.mode);
      const notes = notes0.map(x => ({ ...x }));
      const nt = applyCorrection(notes, key, amount, drumOn, { meter: hy.meter, grid: opts.grid, bpmLo: hy.bpm - 4, bpmHi: hy.bpm + 4 });
      const B = nt.bpb;
      // 1拍目に重い音が来る度合い（偶然なら1/拍数 → 拍数を掛ける）
      let on1 = 0, all = 0;
      notes.forEach((x, i) => { const st = nt.beats[i].s; if (Math.abs(st - Math.round(st)) > 0.01) return; const w = Math.min(2, nt.beats[i].e - st) + 0.4 * x.amp; all += w; if ((((Math.round(st)) % B) + B) % B === 0) on1 += w; });
      const lift = all ? on1 / all * B : 0;
      // 和音との合い方（歌ったままの音で。強い拍の音を重く）
      const H = harmonize(notes, key, { nt }); let ct = 0, cw = 0;
      H.spans.forEach(sp => sp.notes.forEach(x => { const st = nt.beats[notes.indexOf(x)].s; const w = x.d * (Math.abs(st - Math.round(st)) < 0.01 ? 1.5 : 0.7); cw += w; if (sp.chord.tones.includes(pcOf(x.raw))) ct += w; }));
      const chordFit = cw ? ct / cw : 0;
      // 繰り返し（2小節ブロックが他と一致する割合）
      const stc = structure(notes, nt, phrases(notes));
      const nUnits = stc.secs.reduce((a, x) => a + x.units.length, 0);
      const rep = stc.secs.filter(x => x.kind === 'rep').reduce((a, x) => a + x.units.length, 0) / Math.max(1, nUnits);
      // 書きにくさ（8分音符より細かい位置に来る音の割合）
      const cx = nt.beats.filter(b => Math.abs(b.s * 2 - Math.round(b.s * 2)) > 0.01).length / notes.length;
      // 調の外の音（歌ったままの音で）
      const sc = scaleOf(key); if (hy.mode === 'minor') sc.push((key.tonic + 11) % 12);
      let out = 0, tot = 0; notes.forEach(x => { tot += x.d; if (!sc.includes(pcOf(x.raw))) out += x.d; });
      // ボイパがあれば：ドンが1拍目（4拍子なら3拍目も）、パンが裏の拍に来る割合
      let drumFit = 0;
      if (drumOn && drumOn.length >= 4) {
        let ok = 0, n = 0;
        drumOn.forEach(d => { if (d.type !== 'kick' && d.type !== 'snare') return; const b = nt.beatOf(d.t), r = Math.round(b); if (Math.abs(b - r) > 0.2) { n++; return; }
          const k = ((r % B) + B) % B; n++;
          if (d.type === 'kick' ? (k === 0 || (B === 4 && k === 2)) : (k % 2 === 1 || (B === 3 && k === 2))) ok++; });
        drumFit = n ? ok / n : 0;
      }
      // 拍子の周期：音の出だしと音の長さの並びが、1小節（B拍）・2小節（2B拍）ごとに似ているか（自己相関）
      const nS = Math.ceil(maxOf(nt.beats.map(b => b.e)) * 2) + 2, on8 = new Float32Array(nS), len8 = new Float32Array(nS);
      notes.forEach((x, i) => { const k = Math.round(nt.beats[i].s * 2); if (k >= 0 && k < nS) { on8[k] = 1; len8[k] = Math.min(4, (nt.beats[i].e - nt.beats[i].s) * 2); } });
      const ac = (v, L) => { const mu = v.reduce((a, b) => a + b, 0) / v.length; let s1 = 0, c = 0, vv = 0; for (let k = 0; k + L < v.length; k++) { s1 += (v[k] - mu) * (v[k + L] - mu); c++; } v.forEach(x => vv += (x - mu) ** 2); return c && vv ? (s1 / c) / (vv / v.length) : 0; };
      const period = ac(len8, 2 * B) + ac(len8, 4 * B) + ac(on8, 2 * B) + ac(on8, 4 * B);
      // 3:2（1.5倍・2/3倍）のテンポは、拍の取り違えのことが多いので少しだけ選びにくくする
      const score = 2 * period + 0.3 * lift + 2 * chordFit + 1.5 * rep - cx - 2 * (out / tot) + 3 * drumFit - (hy.r32 ? (deepRead.p32 ?? 0.4) : 0) + (key.tonic === key0.tonic && key.mode === key0.mode ? (deepRead.pKey ?? 0.3) : 0);   // 調の判定（主音らしさ・歌い出しと歌い終わり）で一番の調を少し優先。同じ音を使う長調・短調は、和音だけでは差がつかないため
      results.push({ ...hy, tonic: key.tonic, bpm: nt.bpm, score, lift, period, chordFit, rep, cx, drumFit, outScale: out / tot });
      if (onProgress) onProgress((h + 1) / hyps.length, results[results.length - 1]);
      await new Promise(r => setTimeout(r, 0));          // 画面を止めないよう、1通りごとに一息
    }
    results.sort((a, b) => b.score - a.score);
    return { best: results[0], all: results, ms: Date.now() - t0 };
  }

  function removePercNotes(notes, hits) {
    return notes.filter(x => !hits.some(h => Math.abs(x.t0 - h.t) < 0.08 && x.d0 < 0.24));
  }
  return { keyCandidates, keyFamily, setChipOnly: o => { chipPlay.only = o; }, chipify, retune, measureRide, deepRead, removePercNotes, structure, similarity, phrases, arrangeDrumsOnly, KITS, loopPattern, applyCorrection, toMono16k, pitchTrack, notesFromPitch, envelope, detectKey, correct, harmonize, chordLabel, arrange, notate, measures, spell,
    loadMap, preload, schedule, renderOffline, wavBlob, midiBlob, musicXml, fitOctave, FIFTHS, NAMES_S, NAMES_F, scaleOf, isLoaded: () => !!MAP };
})();
