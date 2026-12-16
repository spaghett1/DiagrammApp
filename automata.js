'use strict';

/* =========================================================
   Algorithmen für endliche Automaten und reguläre Ausdrücke
   (wird vor app.js geladen; nutzt zur Laufzeit EPS, buildCtx,
    groupEdges, layoutStates usw. aus app.js)

   Interne Darstellung eines Automaten (FA):
     { n, names: [], starts: [i], acc: Set<i>, edges: [{from, to, sym}], sigma: Set }
   Vollständiger DEA (DFA):
     { n, names: [], start: 0, delta: [Map<sym, i>], acc: Set<i>, sigma: [] }
   ========================================================= */

/* ---------------- Regex-Syntaxbaum mit Vereinfachung ---------------- */

const RX_EMPTY = { t: 'empty' };
const RX_EPS = { t: 'eps' };
function rxSym(v) { return { t: 'sym', v }; }

function rxKey(n) {
  if (n.k) return n.k;
  switch (n.t) {
    case 'empty': return '∅';
    case 'eps': return 'ε';
    case 'sym': return 's:' + n.v;
    case 'star': return (n.k = '*(' + rxKey(n.a) + ')');
    default: return (n.k = n.t + '(' + n.a.map(rxKey).join(',') + ')');
  }
}

function rxAlt(...xs) {
  const out = [], seen = new Set();
  const add = x => {
    if (x.t === 'alt') { x.a.forEach(add); return; }
    if (x.t === 'empty') return;
    const k = rxKey(x);
    if (!seen.has(k)) { seen.add(k); out.push(x); }
  };
  xs.forEach(add);
  // ε ist überflüssig, wenn daneben ein Stern-Ausdruck steht (der enthält ε schon)
  if (seen.has('ε') && out.some(x => x.t === 'star')) out.splice(out.findIndex(x => x.t === 'eps'), 1);
  if (!out.length) return RX_EMPTY;
  return out.length === 1 ? out[0] : { t: 'alt', a: out };
}

function rxCat(...xs) {
  const out = [];
  for (const x of xs) {
    if (x.t === 'empty') return RX_EMPTY;
    if (x.t === 'eps') continue;
    for (const y of x.t === 'cat' ? x.a : [x]) {
      const last = out[out.length - 1];
      if (y.t === 'star' && last?.t === 'star' && rxKey(last) === rxKey(y)) continue;   // r*r* = r*
      out.push(y);
    }
  }
  if (!out.length) return RX_EPS;
  return out.length === 1 ? out[0] : { t: 'cat', a: out };
}

function rxStar(x) {
  if (x.t === 'empty' || x.t === 'eps') return RX_EPS;
  if (x.t === 'star') return x;
  if (x.t === 'alt' && x.a.some(y => y.t === 'eps')) return rxStar(rxAlt(...x.a.filter(y => y.t !== 'eps')));
  return { t: 'star', a: x };
}

const RX_OPS = new Set(['(', ')', '|', '+', '*', '?', '\\', '∪', 'ε', 'λ', '∅']);

/** Ausdruck als Text; unionOp ist '|' oder '+' */
function rxToString(n, unionOp = '|', prec = 0) {
  let s, p;
  switch (n.t) {
    case 'empty': return '∅';
    case 'eps': return 'ε';
    case 'sym': {
      const v = [...n.v].map(c => RX_OPS.has(c) || /\s/.test(c) ? '\\' + c : c).join('');   // Leerraum würde sonst überlesen
      return n.v.length > 1 && prec >= 2 ? '(' + v + ')' : v;
    }
    case 'alt': s = n.a.map(x => rxToString(x, unionOp, 1)).join(unionOp); p = 0; break;
    case 'cat': s = n.a.map(x => rxToString(x, unionOp, 2)).join(''); p = 1; break;
    case 'star': s = rxToString(n.a, unionOp, 3) + '*'; p = 2; break;
  }
  return p < prec ? '(' + s + ')' : s;
}

/* ---------------- Regex einlesen ---------------- */

/** plusMode: 'union' → a+b ist Vereinigung, 'plus' → a+ heißt „eins oder mehr“ */
function parseRegex(src, plusMode) {
  const toks = [], chars = [...(src || '')];
  for (let i = 0; i < chars.length; i++) {
    const c = chars[i];
    if (/\s/.test(c)) continue;
    if (c === '\\') {
      if (i + 1 >= chars.length) throw new Error('„\\“ am Ende des Ausdrucks.');
      toks.push({ k: 'sym', v: chars[++i] });
    } else if (c === '|' || c === '∪') toks.push({ k: '|' });
    else if (c === '+') toks.push({ k: plusMode === 'union' ? '|' : '+' });
    else if ('()*?'.includes(c)) toks.push({ k: c });
    else if (c === 'ε' || c === 'λ') toks.push({ k: 'eps' });
    else if (c === '∅') toks.push({ k: 'empty' });
    else toks.push({ k: 'sym', v: c });
  }
  if (!toks.length) throw new Error('Der Ausdruck ist leer (für das leere Wort ε schreiben).');

  let i = 0;
  const peek = () => toks[i]?.k;
  function union() {
    const parts = [concat()];
    while (peek() === '|') { i++; parts.push(concat()); }
    return parts.length === 1 ? parts[0] : { t: 'alt', a: parts };
  }
  function concat() {
    const parts = [];
    while (i < toks.length && peek() !== '|' && peek() !== ')') parts.push(postfix());
    if (!parts.length) {
      // leere Alternative („a|“, „|a“) oder leere Klammer „()“ – für das leere Wort ε schreiben
      if (peek() === '|' || toks[i - 1]?.k === '|')
        throw new Error(`Operator „${plusMode === 'union' ? '+ / |' : '|'}“ ohne Operanden (für das leere Wort ε schreiben).`);
      throw new Error('Leere Klammer „()“ (für das leere Wort ε schreiben).');
    }
    return parts.length === 1 ? parts[0] : { t: 'cat', a: parts };
  }
  function postfix() {
    let x = atom();
    for (;;) {
      const k = peek();
      if (k === '*') { i++; x = { t: 'star', a: x }; }
      else if (k === '+') { i++; x = { t: 'cat', a: [x, { t: 'star', a: x }] }; }
      else if (k === '?') { i++; x = { t: 'alt', a: [x, { t: 'eps' }] }; }
      else return x;
    }
  }
  function atom() {
    const tk = toks[i++];
    if (!tk) throw new Error('Der Ausdruck endet unerwartet.');
    if (tk.k === 'sym') return { t: 'sym', v: tk.v };
    if (tk.k === 'eps') return { t: 'eps' };
    if (tk.k === 'empty') return { t: 'empty' };
    if (tk.k === '(') {
      const x = union();
      if (toks[i++]?.k !== ')') throw new Error('Schließende Klammer „)“ fehlt.');
      return x;
    }
    if (tk.k === ')') throw new Error('Unerwartete Klammer „)“.');
    throw new Error(`Operator „${tk.k === '|' ? (plusMode === 'union' ? '+ / |' : '|') : tk.k}“ ohne Operanden.`);
  }
  const res = union();
  if (i < toks.length) throw new Error('Unerwartete Klammer „)“.');
  return res;
}

/* ---------------- Thompson-Konstruktion ---------------- */

function thompson(ast) {
  let n = 0;
  const edges = [], sigma = new Set();
  const E = (from, to, sym) => edges.push({ from, to, sym });
  function b(x) {
    if (x.t === 'cat') {
      const parts = x.a.map(b);
      for (let k = 1; k < parts.length; k++) E(parts[k - 1].f, parts[k].s, EPS);
      return { s: parts[0].s, f: parts[parts.length - 1].f };
    }
    const s = n++;
    if (x.t === 'alt') {
      const parts = x.a.map(b), f = n++;
      for (const r of parts) { E(s, r.s, EPS); E(r.f, f, EPS); }
      return { s, f };
    }
    if (x.t === 'star') {
      const r = b(x.a), f = n++;
      E(s, r.s, EPS); E(r.f, r.s, EPS); E(r.f, f, EPS); E(s, f, EPS);
      return { s, f };
    }
    const f = n++;
    if (x.t === 'sym') { sigma.add(x.v); E(s, f, x.v); }
    else if (x.t === 'eps') E(s, f, EPS);
    return { s, f };   // 'empty': kein Übergang
  }
  const r = b(ast);
  return { n, names: null, starts: [r.s], acc: new Set([r.f]), edges, sigma };
}

/* ---------------- Umwandlung Modell ↔ FA ---------------- */

function faFromModel(m) {
  if (!m || (m.kind !== 'dfa' && m.kind !== 'nfa')) throw new Error('Nur für DEA und NEA möglich.');
  const ctx = withModel(m, buildCtx);
  if (ctx.errors.length) throw new Error(ctx.errors[0].msg);
  const sts = m.states.filter(s => s.type === 'state');
  const idx = new Map(sts.map((s, i) => [s.id, i]));
  return {
    n: sts.length,
    names: sts.map(s => s.name || '?'),
    starts: ctx.starts.map(id => idx.get(id)),
    acc: new Set([...ctx.acc].map(id => idx.get(id))),
    edges: ctx.rules.filter(r => idx.has(r.from) && idx.has(r.to))
      .map(r => ({ from: idx.get(r.from), to: idx.get(r.to), sym: r.sym })),
    sigma: new Set(ctx.sigma),
  };
}

/** FA (z. B. aus der Thompson-Konstruktion) als NEA-Modell, Zustände in BFS-Reihenfolge benannt */
function faToModel(fa, name) {
  const order = [], seen = new Set(fa.starts), q = [...fa.starts];
  while (q.length) {
    const s = q.shift();
    order.push(s);
    for (const e of fa.edges) if (e.from === s && !seen.has(e.to)) { seen.add(e.to); q.push(e.to); }
  }
  for (let s = 0; s < fa.n; s++) if (!seen.has(s)) order.push(s);
  const id = s => 'r' + s;
  const states = order.map((s, i) => ({
    id: id(s), type: 'state', activities: '', x: 0, y: 0,
    name: 'q' + i, start: fa.starts.includes(s), accepting: fa.acc.has(s),
  }));
  const transitions = groupEdges(fa.edges.map(e => ({ from: id(e.from), to: id(e.to), sym: e.sym })));
  layoutStates(states, transitions);
  return { name, kind: 'nfa', sigma: [...fa.sigma].join(', '), states, transitions };
}

/** Vollständiger DEA als Modell; dropDead entfernt Zustände, von denen aus kein Endzustand erreichbar ist */
function dfaToModel(d, name, { dropDead = true, rename = false } = {}) {
  let live = new Set(Array.from({ length: d.n }, (_, i) => i));
  if (dropDead) {
    live = new Set(d.acc);
    let grew = true;
    while (grew) {
      grew = false;
      for (let q = 0; q < d.n; q++) {
        if (!live.has(q) && d.sigma.some(a => live.has(d.delta[q].get(a)))) { live.add(q); grew = true; }
      }
    }
    live.add(d.start);
  }
  const kept = [...live].sort((a, b) => a - b);
  const id = q => 'd' + q;
  const states = kept.map((q, i) => ({
    id: id(q), type: 'state', activities: '', x: 0, y: 0,
    name: rename ? 'q' + i : d.names[q], start: q === d.start, accepting: d.acc.has(q),
  }));
  const edges = [];
  for (const q of kept) {
    for (const a of d.sigma) {
      const t = d.delta[q].get(a);
      if (live.has(t)) edges.push({ from: id(q), to: id(t), sym: a });
    }
  }
  const transitions = groupEdges(edges);
  layoutStates(states, transitions);
  return { name, kind: 'dfa', sigma: d.sigma.join(', '), states, transitions };
}

/* ---------------- Determinisieren & Minimieren ---------------- */

function faClosure(fa, set) {
  const res = new Set(set), st = [...set];
  while (st.length) {
    const q = st.pop();
    for (const e of fa.edges) {
      if (e.from === q && e.sym === EPS && !res.has(e.to)) { res.add(e.to); st.push(e.to); }
    }
  }
  return res;
}

/** Potenzmengenkonstruktion → vollständiger DEA (enthält ggf. ∅ als Fangzustand) */
function determinize(fa, sigma = [...fa.sigma], limit = 500) {
  const subsets = [], index = new Map(), delta = [];
  const add = set => {
    const ids = [...set].sort((a, b) => a - b), key = ids.join(',');
    if (!index.has(key)) {
      if (subsets.length >= limit) throw new Error(`Zu viele Zustände (mehr als ${limit}).`);
      index.set(key, subsets.length);
      subsets.push(ids);
    }
    return index.get(key);
  };
  add(faClosure(fa, new Set(fa.starts)));
  for (let i = 0; i < subsets.length; i++) {
    const m = new Map();
    for (const a of sigma) {
      const next = new Set();
      for (const e of fa.edges) if (e.sym === a && subsets[i].includes(e.from)) next.add(e.to);
      m.set(a, add(faClosure(fa, next)));
    }
    delta.push(m);
  }
  const nm = q => fa.names ? fa.names[q] : 'q' + q;
  return {
    n: subsets.length, sigma, start: 0, delta,
    names: subsets.map(ids => !ids.length ? '∅' : ids.length === 1 ? nm(ids[0]) : '{' + ids.map(nm).join(',') + '}'),
    acc: new Set(subsets.flatMap((ids, i) => ids.some(q => fa.acc.has(q)) ? [i] : [])),
  };
}

/** Minimierung durch Verfeinerung der Partition; Ergebnis in BFS-Reihenfolge */
function minimizeD(d) {
  let block = Array.from({ length: d.n }, (_, q) => d.acc.has(q) ? 1 : 0);
  let count = new Set(block).size;
  for (;;) {
    const sigs = new Map(), nb = [];
    for (let q = 0; q < d.n; q++) {
      const sig = block[q] + '|' + d.sigma.map(a => block[d.delta[q].get(a)]).join(',');
      if (!sigs.has(sig)) sigs.set(sig, sigs.size);
      nb.push(sigs.get(sig));
    }
    block = nb;
    if (sigs.size === count) break;
    count = sigs.size;
  }
  const members = new Map();
  for (let q = 0; q < d.n; q++) {
    if (!members.has(block[q])) members.set(block[q], []);
    members.get(block[q]).push(q);
  }
  const order = new Map([[block[d.start], 0]]), queue = [block[d.start]];
  while (queue.length) {
    const b = queue.shift(), rep = members.get(b)[0];
    for (const a of d.sigma) {
      const nb2 = block[d.delta[rep].get(a)];
      if (!order.has(nb2)) { order.set(nb2, order.size); queue.push(nb2); }
    }
  }
  const blocks = [...order.keys()];
  return {
    n: blocks.length, sigma: d.sigma, start: 0,
    names: blocks.map(b => {
      const ms = members.get(b);
      return ms.length === 1 ? d.names[ms[0]] : '[' + ms.map(q => d.names[q]).join(',') + ']';
    }),
    delta: blocks.map(b => new Map(d.sigma.map(a => [a, order.get(block[d.delta[members.get(b)[0]].get(a)])]))),
    acc: new Set(blocks.flatMap((b, i) => d.acc.has(members.get(b)[0]) ? [i] : [])),
  };
}

/* ---------------- Äquivalenz & Produktautomat ---------------- */

/** Kürzestes Wort, bei dem pred(akzeptiert A, akzeptiert B) gilt – oder null */
function findWord(A, B, pred) {
  const key = (p, q) => p + ',' + q;
  const prev = new Map([[key(A.start, B.start), null]]);
  const queue = [[A.start, B.start]];
  while (queue.length) {
    const [p, q] = queue.shift();
    if (pred(A.acc.has(p), B.acc.has(q))) {
      const word = [];
      for (let k = key(p, q); prev.get(k); k = prev.get(k).from) word.unshift(prev.get(k).sym);
      return { word, accA: A.acc.has(p), accB: B.acc.has(q) };
    }
    for (const a of A.sigma) {
      const np = A.delta[p].get(a), nq = B.delta[q].get(a), k = key(np, nq);
      if (!prev.has(k)) { prev.set(k, { from: key(p, q), sym: a }); queue.push([np, nq]); }
    }
  }
  return null;
}

/** Produktautomat zweier vollständiger DEAs mit gleichem Alphabet; op: 'and' | 'or' | 'diff' */
function productDfa(A, B, op, limit = 600) {
  const accept = { and: (x, y) => x && y, or: (x, y) => x || y, diff: (x, y) => x && !y }[op];
  const index = new Map(), pairs = [], delta = [];
  const add = (p, q) => {
    const k = p + ',' + q;
    if (!index.has(k)) {
      if (pairs.length >= limit) throw new Error(`Zu viele Zustände (mehr als ${limit}).`);
      index.set(k, pairs.length);
      pairs.push([p, q]);
    }
    return index.get(k);
  };
  add(A.start, B.start);
  for (let i = 0; i < pairs.length; i++) {
    const [p, q] = pairs[i];
    delta.push(new Map(A.sigma.map(a => [a, add(A.delta[p].get(a), B.delta[q].get(a))])));
  }
  return {
    n: pairs.length, sigma: A.sigma, start: 0, delta,
    names: pairs.map(([p, q]) => `(${A.names[p]},${B.names[q]})`),
    acc: new Set(pairs.flatMap(([p, q], i) => accept(A.acc.has(p), B.acc.has(q)) ? [i] : [])),
  };
}

function complementDfa(d) {
  return { ...d, acc: new Set(Array.from({ length: d.n }, (_, i) => i).filter(i => !d.acc.has(i))) };
}

/* ---------------- Automat → regulärer Ausdruck (Zustandselimination) ---------------- */

function faToRegex(fa) {
  const S = fa.n, F = fa.n + 1;
  const R = new Map();
  const key = (i, j) => i + '>' + j;
  const get = (i, j) => R.get(key(i, j)) || RX_EMPTY;
  const put = (i, j, x) => { if (x.t === 'empty') R.delete(key(i, j)); else R.set(key(i, j), x); };
  const ends = k => k.split('>').map(Number);

  for (const s of fa.starts) put(S, s, rxAlt(get(S, s), RX_EPS));
  for (const f of fa.acc) put(f, F, rxAlt(get(f, F), RX_EPS));
  for (const e of fa.edges) put(e.from, e.to, rxAlt(get(e.from, e.to), e.sym === EPS ? RX_EPS : rxSym(e.sym)));

  const remaining = new Set(Array.from({ length: fa.n }, (_, i) => i));
  while (remaining.size) {
    // Zustand mit den wenigsten Weg-Kombinationen zuerst entfernen → kürzere Ausdrücke
    let k = -1, bestCost = Infinity;
    for (const c of remaining) {
      let ins = 0, outs = 0;
      for (const kk of R.keys()) {
        const [i, j] = ends(kk);
        if (j === c && i !== c) ins++;
        if (i === c && j !== c) outs++;
      }
      if (ins * outs < bestCost) { bestCost = ins * outs; k = c; }
    }
    remaining.delete(k);
    const loop = rxStar(get(k, k));
    const ins = [], outs = [];
    for (const [kk, x] of R) {
      const [i, j] = ends(kk);
      if (j === k && i !== k) ins.push([i, x]);
      if (i === k && j !== k) outs.push([j, x]);
    }
    for (const [i, a] of ins) for (const [j, b] of outs) put(i, j, rxAlt(get(i, j), rxCat(a, loop, b)));
    for (const kk of [...R.keys()]) {
      const [i, j] = ends(kk);
      if (i === k || j === k) R.delete(kk);
    }
  }
  return get(S, F);
}

/* ---------------- LaTeX / TikZ ---------------- */

const TEX_MAP = {
  '\\': '\\textbackslash{}', '{': '\\{', '}': '\\}', '#': '\\#', '$': '\\$', '%': '\\%', '&': '\\&',
  '_': '\\_', '^': '\\^{}', '~': '\\~{}', 'ε': '$\\varepsilon$', 'λ': '$\\lambda$', '□': '$\\sqcup$',
  '∅': '$\\emptyset$', '⊥': '$\\bot$', '→': '$\\rightarrow$', '⊢': '$\\vdash$', '∪': '$\\cup$', '·': '$\\cdot$',
};
function texEsc(s) { return [...String(s)].map(c => TEX_MAP[c] ?? c).join(''); }

/** q0 → $q_{0}$, sonst normal maskiert */
function texName(name) {
  const m = String(name || '').match(/^([A-Za-z]+)_?(\d+)$/);
  return m ? `$${m[1]}_{${m[2]}}$` : texEsc(name || '');
}

function tikzCode(standalone) {
  const auto = isAuto();
  const geos = layoutTransitions();
  const f = v => (Math.round(v * 100) / 100).toString();
  const P = s => `(${f(s.x / 60)},${f(-s.y / 60)})`;
  const nid = new Map(model.states.map((s, i) => [s.id, 'n' + i]));
  const out = [];

  out.push(`\\begin{tikzpicture}[>=Stealth, semithick, auto, every state/.style={minimum size=9mm}${auto ? ', initial text=' : ''}]`);
  for (const s of model.states) {
    const id = nid.get(s.id);
    if (auto) {
      const opts = ['state'];
      if (s.start) opts.push('initial');
      if (s.accepting && KINDS[model.kind].acceptor) opts.push('accepting');
      const label = model.kind === 'moore' ? `${texName(s.name)} / ${texEsc(s.output ?? '')}` : texName(s.name);
      out.push(`  \\node[${opts.join(', ')}] (${id}) at ${P(s)} {${label}};`);
    } else if (s.type === 'initial') {
      out.push(`  \\node[circle, fill, inner sep=3.5pt] (${id}) at ${P(s)} {};`);
    } else if (s.type === 'final') {
      out.push(`  \\node[circle, fill, inner sep=3pt, draw, double, double distance=1.6pt] (${id}) at ${P(s)} {};`);
    } else {
      const acts = activityLines(s);
      const w = f(nodeSize(s).w / 60);
      out.push(acts.length
        ? `  \\node[draw, rounded corners=4pt, rectangle split, rectangle split parts=2, align=left, minimum width=${w}cm] (${id}) at ${P(s)} {\\textbf{${texEsc(s.name)}} \\nodepart{two} ${acts.map(texEsc).join(' \\\\ ')}};`
        : `  \\node[draw, rounded corners=4pt, minimum width=${w}cm, minimum height=8mm] (${id}) at ${P(s)} {\\textbf{${texEsc(s.name)}}};`);
    }
  }
  for (const t of model.transitions) {
    const geo = geos.get(t.id), a = byId(t.from), b = byId(t.to);
    if (!geo || !a || !b) continue;
    const opts = [];
    let swap = false;
    if (a === b) {
      const phi = Math.round(-geo.theta * 180 / Math.PI);
      opts.push(`out=${phi + 15}`, `in=${phi - 15}`, 'loop');
    } else if (geo.curv) {
      const len = Math.hypot(b.x - a.x, b.y - a.y) || 1;
      const deg = Math.max(5, Math.min(80, Math.round(Math.atan(4 * Math.abs(geo.curv) / len) * 180 / Math.PI)));
      // positive Krümmung biegt (auf dem Bildschirm) nach rechts
      opts.push(geo.curv > 0 ? `bend right=${deg}` : `bend left=${deg}`);
      swap = geo.curv < 0;
    }
    const lines = (t.label || '').split('\n').map(l => l.trim()).filter(Boolean);
    const node = lines.length
      ? ` node[align=center${swap ? ', swap' : ''}] {${lines.map(texEsc).join(' \\\\ ')}}`
      : '';
    out.push(`  \\path[->] (${nid.get(t.from)}) edge${opts.length ? '[' + opts.join(', ') + ']' : ''}${node} (${nid.get(t.to)});`);
  }
  out.push('\\end{tikzpicture}');

  const libs = '\\usetikzlibrary{automata, arrows.meta, shapes.multipart}';
  if (!standalone) return `% Benötigt: \\usepackage{tikz} und ${libs}\n` + out.join('\n') + '\n';
  return `\\documentclass[tikz, border=6pt]{standalone}\n${libs}\n\\begin{document}\n` + out.join('\n') + '\n\\end{document}\n';
}
