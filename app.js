'use strict';

/* =========================================================
   Zustandsdiagramm-Editor  (UML + Automaten der Theoretischen Informatik)
   Datenmodell:
     { name, kind: 'uml'|'dfa'|'nfa'|'pda'|'tm'|'mealy'|'moore',
       sigma, stackStart, pdaAccept,
       states: [{id, type: 'state'|'initial'|'final', name, x, y, activities,
                 start, accepting, output}],
       transitions: [{id, from, to, label}] }
   ========================================================= */

const NS = 'http://www.w3.org/2000/svg';
const svg = document.getElementById('canvas');
const world = document.getElementById('world');
const panel = document.getElementById('panel');
const gridPattern = document.getElementById('grid');
const nameInput = document.getElementById('diagramName');
const kindSelect = document.getElementById('kindSelect');
const simbar = document.getElementById('simbar');
const simWord = document.getElementById('simWord');
const simVerdict = document.getElementById('simVerdict');
const simView = document.getElementById('simView');
const STORAGE_KEY = 'zustandsdiagrammApp.v1';

const C = {
  fill: '#eef3ff', stroke: '#3b5bdb', text: '#1b1f2a',
  line: '#4a4f5c', sel: '#e8590c', pseudo: '#1b1f2a',
  active: '#fff3bf', activeStroke: '#f08c00',
  ok: '#2f9e44', okFill: '#d3f9d8', bad: '#e03131', badFill: '#ffe3e3',
};
const FONT_FAMILY = '"Segoe UI", system-ui, sans-serif';
const GRID = 10;

const KINDS = {
  uml:   { label: 'UML-Zustandsdiagramm', auto: false },
  dfa:   { label: 'DEA (deterministischer endl. Automat)', short: 'DEA', auto: true, acceptor: true },
  nfa:   { label: 'NEA / ε-NEA', short: 'NEA', auto: true, acceptor: true },
  pda:   { label: 'Kellerautomat (PDA)', short: 'Kellerautomat', auto: true, acceptor: true },
  tm:    { label: 'Turingmaschine', short: 'Turingmaschine', auto: true, acceptor: true },
  mealy: { label: 'Mealy-Automat', short: 'Mealy-Automat', auto: true, acceptor: false },
  moore: { label: 'Moore-Automat', short: 'Moore-Automat', auto: true, acceptor: false },
};

const LABEL_HELP = {
  dfa:   { ph: 'a, b', help: 'Eingabesymbole, durch Komma getrennt.', syms: [] },
  nfa:   { ph: 'a, ε', help: 'Eingabesymbole, durch Komma getrennt. ε (oder „eps“) für Spontanübergänge.', syms: ['ε'] },
  pda:   { ph: 'a, # / A#\nε, A / ε', help: 'Eine Regel pro Zeile:  Eingabe, Kellertop / neuer Kellerinhalt  (linkes Symbol = oben). ε erlaubt.', syms: ['ε', '#'] },
  tm:    { ph: 'a / X, R\n□ / □, L', help: 'Eine Regel pro Zeile:  gelesen / geschrieben, Richtung  (L, R oder N). □ oder _ = Blank.', syms: ['□'] },
  mealy: { ph: 'a / 0\nb / 1', help: 'Eingabe / Ausgabe – eine Regel pro Zeile (oder durch Komma getrennt).', syms: [] },
  moore: { ph: 'a, b', help: 'Eingabesymbole, durch Komma getrennt. Die Ausgabe steht am Zustand.', syms: [] },
};

const EPS = 'ε';
const BLANK = '□';
const EPS_ALIASES = new Set(['ε', 'eps', 'epsilon', 'λ', 'lambda']);
const RUN_LIMIT = { dfa: 100000, nfa: 100000, mealy: 100000, moore: 100000, pda: 500, tm: 10000 };

let model = emptyModel();
let selected = null;          // {kind: 'state'|'transition', id}
let mode = 'select';
let view = { x: 0, y: 0, k: 1 };
let drag = null;
let pendingSnap = null;
let sim = null;               // laufende Simulation
let hl = null;                // Hervorhebung beim Zeichnen
let exporting = false;
let batchText = '';
let batchResults = null;
const openSections = {};
const undoStack = [];
const redoStack = [];

/* ---------------- Hilfsfunktionen ---------------- */

function emptyModel(kind = 'uml') {
  return { name: 'Neues Diagramm', kind, sigma: '', stackStart: '#', pdaAccept: 'final', states: [], transitions: [] };
}
function uid(p) { return p + Date.now().toString(36) + Math.random().toString(36).slice(2, 6); }
function byId(id) { return model.states.find(s => s.id === id); }
function nameOf(id) { return byId(id)?.name || '?'; }
function snapToGrid(v) { return Math.round(v / GRID) * GRID; }
function snapshot() { return JSON.stringify(model); }
function isAuto() { return !!KINDS[model.kind]?.auto; }
function isEps(t) { return EPS_ALIASES.has(String(t).trim().toLowerCase()); }
function normBlank(t) { return (t === '_' || t === '□' || t === '␣') ? BLANK : t; }
function esc(s) {
  return String(s).replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
}
function joinSyms(arr) { return arr.some(x => x.length > 1) ? arr.join(' ') : arr.join(''); }
function setStr(arr) { return arr.length ? '{' + arr.join(', ') + '}' : '∅'; }
function realStates() { return model.states.filter(s => s.type === 'state'); }

function normalizeModel(m) {
  const d = emptyModel();
  return { ...d, ...m, kind: KINDS[m.kind] ? m.kind : 'uml' };
}

function el(tag, attrs = {}, parent) {
  const e = document.createElementNS(NS, tag);
  for (const [k, v] of Object.entries(attrs)) e.setAttribute(k, v);
  if (parent) parent.appendChild(e);
  return e;
}

const measureCtx = document.createElement('canvas').getContext('2d');
function textWidth(text, size, bold) {
  measureCtx.font = `${bold ? 'bold ' : ''}${size}px ${FONT_FAMILY}`;
  return measureCtx.measureText(text).width;
}

function activityLines(s) {
  return (s.activities || '').split('\n').map(l => l.trim()).filter(Boolean);
}

function stateText(s) {
  return model.kind === 'moore' ? `${s.name || ''} / ${s.output ?? ''}` : (s.name || '');
}

function nodeSize(s) {
  if (s.type === 'initial') return { r: 11 };
  if (s.type === 'final') return { r: 14 };
  if (isAuto()) return { r: Math.max(24, Math.ceil(textWidth(stateText(s), 15) / 2) + 12) };
  const lines = activityLines(s);
  let w = textWidth(s.name || ' ', 15, true) + 40;
  for (const l of lines) w = Math.max(w, textWidth(l, 13) + 30);
  w = Math.max(120, Math.ceil(w));
  const h = lines.length ? 44 + lines.length * 18 + 8 : 50;
  return { w, h };
}

/** Punkt auf dem Rand des Knotens in Richtung (tx, ty) */
function boundary(s, tx, ty) {
  const dx = tx - s.x, dy = ty - s.y;
  if (!dx && !dy) return { x: s.x, y: s.y };
  const sz = nodeSize(s);
  if (sz.r) {
    const len = Math.hypot(dx, dy);
    return { x: s.x + dx / len * sz.r, y: s.y + dy / len * sz.r };
  }
  const t = Math.min(dx ? (sz.w / 2) / Math.abs(dx) : Infinity,
                     dy ? (sz.h / 2) / Math.abs(dy) : Infinity);
  return { x: s.x + dx * t, y: s.y + dy * t };
}

function stateLabel(s) {
  if (s.type === 'initial') return '● Start' + (s.name ? ` (${s.name})` : '');
  if (s.type === 'final') return '◉ Ende' + (s.name ? ` (${s.name})` : '');
  return (s.name || '(ohne Namen)') + (isAuto() && s.start ? '  (Start)' : '');
}

/* ---------------- Geometrie der Übergänge ---------------- */

const LABEL_LH = 16;

function labelSize(t) {
  const lines = (t.label || '').split('\n').map(l => l.trim()).filter(Boolean);
  if (!lines.length) return null;
  return { w: Math.max(...lines.map(l => textWidth(l, 13))) + 8, h: lines.length * LABEL_LH };
}

function attachLabel(geo, ls) {
  geo.box = ls ? { x0: geo.lx - ls.w / 2, x1: geo.lx + ls.w / 2, y0: geo.ly - ls.h / 2, y1: geo.ly + ls.h / 2 } : null;
  geo.handle = geo.pts[Math.floor(geo.pts.length / 2)];
  return geo;
}

function sampleQuad(p1, c, p2, n = 12) {
  const pts = [];
  for (let i = 0; i <= n; i++) {
    const t = i / n, u = 1 - t;
    pts.push({ x: u * u * p1.x + 2 * u * t * c.x + t * t * p2.x, y: u * u * p1.y + 2 * u * t * c.y + t * t * p2.y });
  }
  return pts;
}

function sampleCubic(p1, c1, c2, p2, n = 14) {
  const pts = [];
  for (let i = 0; i <= n; i++) {
    const t = i / n, u = 1 - t;
    const k0 = u * u * u, k1 = 3 * u * u * t, k2 = 3 * u * t * t, k3 = t * t * t;
    pts.push({ x: k0 * p1.x + k1 * c1.x + k2 * c2.x + k3 * p2.x, y: k0 * p1.y + k1 * c1.y + k2 * c2.y + k3 * p2.y });
  }
  return pts;
}

/** Bogen von a nach b; curv = Abstand der Bogenmitte von der Verbindungslinie */
function curveGeometry(a, b, curv, ls) {
  const dx = b.x - a.x, dy = b.y - a.y, len = Math.hypot(dx, dy) || 1;
  const nx = -dy / len, ny = dx / len;
  let geo;
  if (!curv) {
    const p1 = boundary(a, b.x, b.y), p2 = boundary(b, a.x, a.y);
    const c = { x: (p1.x + p2.x) / 2, y: (p1.y + p2.y) / 2 };
    geo = { d: `M ${p1.x} ${p1.y} L ${p2.x} ${p2.y}`, lx: c.x, ly: c.y, pts: sampleQuad(p1, c, p2) };
  } else {
    const c = { x: (a.x + b.x) / 2 + nx * curv * 2, y: (a.y + b.y) / 2 + ny * curv * 2 };
    const p1 = boundary(a, c.x, c.y), p2 = boundary(b, c.x, c.y);
    geo = {
      d: `M ${p1.x} ${p1.y} Q ${c.x} ${c.y} ${p2.x} ${p2.y}`,
      lx: 0.25 * p1.x + 0.5 * c.x + 0.25 * p2.x,
      ly: 0.25 * p1.y + 0.5 * c.y + 0.25 * p2.y,
      pts: sampleQuad(p1, c, p2),
    };
  }
  // Beschriftung neben den Pfeil setzen: bei Bögen auf die Außenseite, bei Geraden oberhalb/rechts
  if (ls) {
    const side = curv > 0 ? 1 : curv < 0 ? -1 : (ny < -1e-6 || (Math.abs(ny) < 1e-6 && nx > 0)) ? 1 : -1;
    const off = Math.abs(nx) * ls.w / 2 + Math.abs(ny) * ls.h / 2 + 5;
    geo.lx += side * nx * off;
    geo.ly += side * ny * off;
  }
  return attachLabel(geo, ls);
}

/** Schleife am Knoten a in Richtung theta (Bogenmaß, -π/2 = oben) */
function loopGeometry(a, theta, index, ls) {
  const u = { x: Math.cos(theta), y: Math.sin(theta) }, perp = { x: -u.y, y: u.x };
  const far = 1000;
  const p1 = boundary(a, a.x + Math.cos(theta - 0.45) * far, a.y + Math.sin(theta - 0.45) * far);
  const p2 = boundary(a, a.x + Math.cos(theta + 0.45) * far, a.y + Math.sin(theta + 0.45) * far);
  const h = 50 + index * 28, spread = 24 + index * 10;
  const c1 = { x: p1.x + u.x * h - perp.x * spread, y: p1.y + u.y * h - perp.y * spread };
  const c2 = { x: p2.x + u.x * h + perp.x * spread, y: p2.y + u.y * h + perp.y * spread };
  const apex = { x: (p1.x + 3 * c1.x + 3 * c2.x + p2.x) / 8, y: (p1.y + 3 * c1.y + 3 * c2.y + p2.y) / 8 };
  const off = 8 + (ls ? Math.abs(u.y) * ls.h / 2 + Math.abs(u.x) * ls.w / 2 : 0);
  return attachLabel({
    d: `M ${p1.x} ${p1.y} C ${c1.x} ${c1.y}, ${c2.x} ${c2.y}, ${p2.x} ${p2.y}`,
    lx: apex.x + u.x * off, ly: apex.y + u.y * off,
    pts: sampleCubic(p1, c1, c2, p2),
  }, ls);
}

function segCross(a, b, c, d) {
  const o = (p, q, r) => (q.x - p.x) * (r.y - p.y) - (q.y - p.y) * (r.x - p.x);
  const d1 = o(c, d, a), d2 = o(c, d, b), d3 = o(a, b, c), d4 = o(a, b, d);
  return ((d1 > 0) !== (d2 > 0)) && ((d3 > 0) !== (d4 > 0));
}

function bboxOf(pts) {
  let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
  for (const p of pts) { x0 = Math.min(x0, p.x); y0 = Math.min(y0, p.y); x1 = Math.max(x1, p.x); y1 = Math.max(y1, p.y); }
  return { x0, y0, x1, y1 };
}
function boxOverlap(a, b, m = 0) { return a.x0 - m < b.x1 && b.x0 - m < a.x1 && a.y0 - m < b.y1 && b.y0 - m < a.y1; }

function crossings(p, q) {
  if (!boxOverlap(bboxOf(p), bboxOf(q))) return 0;
  let n = 0;
  for (let i = 1; i < p.length; i++) for (let j = 1; j < q.length; j++) if (segCross(p[i - 1], p[i], q[j - 1], q[j])) n++;
  return n;
}

function polyHitsBox(pts, box) {
  for (let i = 0; i < pts.length; i++) {
    const p = pts[i], m = i ? { x: (p.x + pts[i - 1].x) / 2, y: (p.y + pts[i - 1].y) / 2 } : p;
    for (const q of [p, m]) if (q.x > box.x0 && q.x < box.x1 && q.y > box.y0 && q.y < box.y1) return true;
  }
  return false;
}

function nodeBox(s, m) {
  const sz = nodeSize(s);
  const hw = (sz.r ?? sz.w / 2) + m, hh = (sz.r ?? sz.h / 2) + m;
  return { x0: s.x - hw, x1: s.x + hw, y0: s.y - hh, y1: s.y + hh };
}

function hitsNode(s, p, m) {
  const sz = nodeSize(s);
  if (sz.r) return Math.hypot(p.x - s.x, p.y - s.y) < sz.r + m;
  return Math.abs(p.x - s.x) < sz.w / 2 + m && Math.abs(p.y - s.y) < sz.h / 2 + m;
}

/** Bewertet eine Kandidatenkurve: Knoten überdecken, Kreuzungen, überlagerte Beschriftungen */
function scoreGeo(geo, item, others) {
  let s = geo.penalty || 0;
  for (const n of model.states) {
    if (n === item.a || n === item.b) continue;
    if (geo.pts.some(p => hitsNode(n, p, 10))) s += 100;
    if (geo.box && boxOverlap(geo.box, nodeBox(n, 4))) s += 60;
  }
  for (const o of others) {
    s += 8 * crossings(geo.pts, o.pts);
    if (geo.box && o.box && boxOverlap(geo.box, o.box, 2)) s += 12;
    if (geo.box && polyHitsBox(o.pts, geo.box)) s += 6;
    if (o.box && polyHitsBox(geo.pts, o.box)) s += 6;
  }
  return s;
}

/** Berechnet die Kurven aller Übergänge (manuell gebogene bleiben, wie sie sind) */
function layoutTransitions() {
  const counts = {}, items = [];
  for (const t of model.transitions) {
    const a = byId(t.from), b = byId(t.to);
    if (!a || !b) continue;
    const key = t.from + '>' + t.to;
    counts[key] = (counts[key] ?? -1) + 1;
    const index = counts[key];
    const ls = labelSize(t);
    let cands;
    if (a === b) {
      if (t.angle != null) cands = [loopGeometry(a, t.angle, index, ls)];
      else {
        const angles = [-Math.PI / 2, Math.PI / 2, 0, Math.PI, -Math.PI / 4, -3 * Math.PI / 4, Math.PI / 4, 3 * Math.PI / 4];
        cands = angles.map((th, i) => Object.assign(loopGeometry(a, th, index, ls), { penalty: i ? 2 + i * 0.3 : 0 }));
      }
    } else if (t.bend != null) {
      cands = [curveGeometry(a, b, t.bend, ls)];
    } else {
      const hasReverse = model.transitions.some(o => o.from === t.to && o.to === t.from);
      const base = (hasReverse ? 28 : 0) + index * 32;
      cands = [Object.assign(curveGeometry(a, b, base, ls), { penalty: 0 })];
      for (let k = 1; k <= 8; k++) {
        for (const curv of [base + k * 22, base - k * 22]) {
          if (hasReverse && Math.abs(curv) < 20) continue;    // Hin- und Rückpfeil nicht übereinander
          const flip = Math.sign(curv) !== Math.sign(base || 1);
          cands.push(Object.assign(curveGeometry(a, b, curv, ls), { penalty: k * 1.5 + (flip ? (hasReverse ? 3 : 0.5) : 0) }));
        }
      }
    }
    items.push({ t, a, b, cands, geo: cands[0] });
  }

  // Startpfeile als feste Hindernisse
  const fixed = [];
  if (isAuto()) {
    for (const s of model.states) {
      if (!s.start || s.type !== 'state') continue;
      const r = nodeSize(s).r;
      fixed.push({ pts: [{ x: s.x - r - 40, y: s.y }, { x: s.x - r, y: s.y }], box: null });
    }
  }

  for (let pass = 0; pass < 2; pass++) {
    for (const it of items) {
      if (it.cands.length < 2) continue;
      const others = fixed.concat(items.filter(o => o !== it).map(o => o.geo));
      let best = null, bestScore = Infinity;
      for (const c of it.cands) {
        const sc = scoreGeo(c, it, others);
        if (sc < bestScore) { best = c; bestScore = sc; }
        if (sc === 0) break;
      }
      it.geo = best;
    }
  }
  return new Map(items.map(it => [it.t.id, it.geo]));
}

/* ---------------- Zeichnen ---------------- */

function currentHighlight() {
  if (exporting || !sim || !isAuto()) return null;
  const c = sim.steps[sim.idx];
  return { active: c.active || new Set(), used: c.used || new Set(), verdict: c.done ? c.accepted : undefined };
}

function render() {
  hl = currentHighlight();
  world.textContent = '';
  const tLayer = el('g', {}, world);
  const lLayer = el('g', {}, world);   // Beschriftungen über allen Pfeilen
  const nLayer = el('g', {}, world);

  const geos = layoutTransitions();
  for (const t of model.transitions) {
    const geo = geos.get(t.id);
    if (geo) drawTransition(tLayer, lLayer, t, geo);
  }
  for (const s of model.states) drawNode(nLayer, s);

  if (drag && drag.type === 'link' && drag.cur) {
    const a = byId(drag.from);
    const p = boundary(a, drag.cur.x, drag.cur.y);
    el('path', {
      d: `M ${p.x} ${p.y} L ${drag.cur.x} ${drag.cur.y}`,
      stroke: C.sel, 'stroke-width': 1.6, 'stroke-dasharray': '6 4',
      fill: 'none', 'marker-end': 'url(#arrowSel)', 'pointer-events': 'none',
    }, world);
  }
  applyView();
}

function drawTransition(layer, labelLayer, t, geo) {
  const isSel = selected?.kind === 'transition' && selected.id === t.id;
  const used = !isSel && hl?.used.has(t.id);
  const col = isSel ? C.sel : used ? C.ok : C.line;
  const g = el('g', { 'data-kind': 'transition', 'data-id': t.id, class: 'transition' }, layer);
  el('path', { d: geo.d, fill: 'none', stroke: 'transparent', 'stroke-width': 14 }, g);
  el('path', {
    d: geo.d, fill: 'none', stroke: col,
    'stroke-width': isSel ? 2.4 : used ? 2.8 : 1.6,
    'marker-end': isSel ? 'url(#arrowSel)' : used ? 'url(#arrowUsed)' : 'url(#arrow)',
  }, g);
  if (isSel && !exporting) {
    el('circle', { cx: geo.handle.x, cy: geo.handle.y, r: 5, fill: '#ffffff', stroke: C.sel, 'stroke-width': 2, class: 'bend-handle' }, g);
  }
  const lg = el('g', { 'data-kind': 'transition', 'data-id': t.id, class: 'transition' }, labelLayer);
  const lines = (t.label || '').split('\n').map(l => l.trim()).filter(Boolean);
  const lh = LABEL_LH;
  const y0 = geo.ly - (lines.length - 1) * lh / 2;
  lines.forEach((line, i) => {
    const tx = el('text', {
      x: geo.lx, y: y0 + i * lh, 'text-anchor': 'middle', 'dominant-baseline': 'central',
      'font-family': FONT_FAMILY, 'font-size': 13,
      fill: isSel ? C.sel : used ? C.ok : C.text, 'font-weight': used ? 'bold' : 'normal',
      stroke: '#ffffff', 'stroke-width': 4, 'stroke-linejoin': 'round', 'paint-order': 'stroke',
    }, lg);
    tx.textContent = line;
  });
}

function drawNode(layer, s) {
  const isSel = selected?.kind === 'state' && selected.id === s.id;
  const g = el('g', { 'data-kind': 'state', 'data-id': s.id, class: 'node' }, layer);
  const sz = nodeSize(s);

  if (s.type === 'initial') {
    el('circle', { cx: s.x, cy: s.y, r: sz.r, fill: isSel ? C.sel : C.pseudo }, g);
    return;
  }
  if (s.type === 'final') {
    const col = isSel ? C.sel : C.pseudo;
    el('circle', { cx: s.x, cy: s.y, r: sz.r, fill: '#ffffff', stroke: col, 'stroke-width': 2 }, g);
    el('circle', { cx: s.x, cy: s.y, r: sz.r - 5, fill: col }, g);
    return;
  }

  if (isAuto()) {
    const act = hl?.active.has(s.id);
    let fill = C.fill, stroke = C.stroke;
    if (act) {
      if (hl.verdict === true) { fill = C.okFill; stroke = C.ok; }
      else if (hl.verdict === false) { fill = C.badFill; stroke = C.bad; }
      else { fill = C.active; stroke = C.activeStroke; }
    }
    if (isSel) stroke = C.sel;
    if (s.start) {
      const x2 = s.x - sz.r;
      el('line', { x1: x2 - 40, y1: s.y, x2, y2: s.y, stroke: C.line, 'stroke-width': 1.8, 'marker-end': 'url(#arrow)' }, g);
    }
    el('circle', { cx: s.x, cy: s.y, r: sz.r, fill, stroke, 'stroke-width': isSel || act ? 2.6 : 1.8 }, g);
    if (s.accepting && KINDS[model.kind].acceptor) {
      el('circle', { cx: s.x, cy: s.y, r: sz.r - 5, fill: 'none', stroke, 'stroke-width': 1.6 }, g);
    }
    const tx = el('text', {
      x: s.x, y: s.y, 'text-anchor': 'middle', 'dominant-baseline': 'central',
      'font-family': FONT_FAMILY, 'font-size': 15, fill: C.text,
    }, g);
    tx.textContent = stateText(s);
    return;
  }

  const x = s.x - sz.w / 2, y = s.y - sz.h / 2;
  el('rect', {
    x, y, width: sz.w, height: sz.h, rx: 12,
    fill: C.fill, stroke: isSel ? C.sel : C.stroke, 'stroke-width': isSel ? 2.6 : 1.6,
  }, g);

  const lines = activityLines(s);
  const name = el('text', {
    x: s.x, y: lines.length ? y + 22 : s.y,
    'text-anchor': 'middle', 'dominant-baseline': 'central',
    'font-family': FONT_FAMILY, 'font-size': 15, 'font-weight': 'bold', fill: C.text,
  }, g);
  name.textContent = s.name;

  if (lines.length) {
    el('line', { x1: x, y1: y + 40, x2: x + sz.w, y2: y + 40, stroke: isSel ? C.sel : C.stroke, 'stroke-width': 1 }, g);
    lines.forEach((l, i) => {
      const t = el('text', {
        x: x + 14, y: y + 58 + i * 18,
        'font-family': FONT_FAMILY, 'font-size': 13, fill: C.text,
      }, g);
      t.textContent = l;
    });
  }
}

function applyView() {
  const tr = `translate(${view.x} ${view.y}) scale(${view.k})`;
  world.setAttribute('transform', tr);
  gridPattern.setAttribute('patternTransform', tr);
}

/* =========================================================
   Automaten: Regeln einlesen
   ========================================================= */

/** Übergangsbeschriftungen in Regeln übersetzen */
function parseRules() {
  const k = model.kind, rules = [], errors = [];
  for (const t of model.transitions) {
    const a = byId(t.from), b = byId(t.to);
    if (!a || !b || a.type !== 'state' || b.type !== 'state') continue;
    const text = (t.label || '').trim();
    const where = `${a.name || '?'} → ${b.name || '?'}`;
    const err = msg => errors.push({ tid: t.id, msg: `${where}: ${msg}` });
    const base = { tid: t.id, from: t.from, to: t.to };
    if (!text) { err('keine Beschriftung'); continue; }

    if (k === 'dfa' || k === 'nfa' || k === 'moore') {
      for (const tok of text.split(/[,\n]/).map(s => s.trim()).filter(Boolean)) {
        rules.push({ ...base, sym: isEps(tok) ? EPS : tok });
      }
    } else if (k === 'mealy') {
      for (const part of text.split(/[,\n]/).map(s => s.trim()).filter(Boolean)) {
        const m = part.match(/^(.+?)\s*\/\s*(.*)$/);
        if (!m) { err(`„${part}“ – erwartet „Eingabe / Ausgabe“`); continue; }
        rules.push({ ...base, sym: isEps(m[1]) ? EPS : m[1].trim(), out: isEps(m[2]) ? '' : m[2].trim() });
      }
    } else if (k === 'pda') {
      for (const line of text.split('\n').map(s => s.trim()).filter(Boolean)) {
        const m = line.match(/^(.+?)\s*,\s*(.+?)\s*(?:\/|→|->)\s*(.*)$/);
        if (!m) { err(`„${line}“ – erwartet „Eingabe, Kellertop / neuer Inhalt“`); continue; }
        rules.push({
          ...base, sym: isEps(m[1]) ? EPS : m[1].trim(),
          pop: isEps(m[2]) ? EPS : m[2].trim(), push: m[3].trim(),
        });
      }
    } else if (k === 'tm') {
      for (const line of text.split('\n').map(s => s.trim()).filter(Boolean)) {
        const m = line.match(/^(\S+?)\s*(?:\/|→|->|;)\s*(\S+?)\s*[,;]\s*([LRNS])$/i);
        if (!m) { err(`„${line}“ – erwartet „gelesen / geschrieben, L|R|N“`); continue; }
        let dir = m[3].toUpperCase();
        if (dir === 'S') dir = 'N';
        rules.push({ ...base, read: normBlank(m[1]), write: normBlank(m[2]), dir });
      }
    }
  }
  return { rules, errors };
}

function splitList(text) {
  return (text || '').split(/[\s,;]+/).map(s => s.trim()).filter(s => s && !isEps(s));
}

/** Zerlegt einen String gierig in bekannte (auch mehrbuchstabige) Symbole */
function tokenize(str, known) {
  str = (str || '').trim();
  if (!str || isEps(str)) return [];
  if (/\s/.test(str)) return str.split(/\s+/).filter(t => t && !isEps(t));
  const multi = [...known].filter(s => s.length > 1).sort((a, b) => b.length - a.length);
  const out = [];
  let i = 0;
  while (i < str.length) {
    const m = multi.find(s => str.startsWith(s, i));
    if (m) { out.push(m); i += m.length; continue; }
    const ch = String.fromCodePoint(str.codePointAt(i));
    out.push(ch);
    i += ch.length;
  }
  return out;
}

function buildCtx() {
  const { rules, errors } = parseRules();
  const sts = realStates();
  const ctx = {
    kind: model.kind, rules, errors,
    starts: sts.filter(s => s.start).map(s => s.id),
    acc: new Set(sts.filter(s => s.accepting).map(s => s.id)),
  };
  if (model.kind === 'pda') {
    ctx.stackStart = (model.stackStart || '').trim() || '#';
    ctx.acceptMode = model.pdaAccept === 'empty' ? 'empty' : 'final';
    const known = new Set([ctx.stackStart]);
    for (const r of rules) if (r.pop !== EPS) known.add(r.pop);
    for (const r of rules) r.pushSyms = tokenize(isEps(r.push) ? '' : r.push, known);
    ctx.gamma = new Set(known);
    for (const r of rules) r.pushSyms.forEach(x => ctx.gamma.add(x));
  }
  if (model.kind === 'tm') {
    ctx.gamma = new Set([BLANK]);
    for (const r of rules) { ctx.gamma.add(r.read); ctx.gamma.add(r.write); }
  }
  ctx.sigma = inputAlphabet(ctx);
  return ctx;
}

/** Eingabealphabet: deklariert oder aus den Übergängen abgeleitet */
function inputAlphabet(ctx) {
  const declared = splitList(model.sigma);
  if (declared.length) return new Set(declared);
  const s = new Set();
  for (const r of ctx.rules) {
    if (ctx.kind === 'tm') { if (r.read !== BLANK) s.add(r.read); }
    else if (r.sym !== EPS) s.add(r.sym);
  }
  return s;
}

function tokenizeWord(w, ctx) {
  const known = new Set(ctx.sigma);
  return tokenize(w, known).map(t => ctx.kind === 'tm' ? normBlank(t) : t);
}

function closure(ctx, set, used) {
  const res = new Set(set), stack = [...set];
  while (stack.length) {
    const id = stack.pop();
    for (const r of ctx.rules) {
      if (r.from === id && r.sym === EPS) {
        if (used) used.add(r.tid);
        if (!res.has(r.to)) { res.add(r.to); stack.push(r.to); }
      }
    }
  }
  return res;
}

/* =========================================================
   Simulation
   ========================================================= */

const ENGINES = {
  fa: {
    init(run) {
      const used = new Set();
      return this.check(run, { pos: 0, states: closure(run.ctx, new Set(run.ctx.starts), used), used });
    },
    check(run, c) {
      c.active = c.states;
      if (c.pos === run.tokens.length) {
        c.done = true;
        c.accepted = [...c.states].some(id => run.ctx.acc.has(id));
      } else if (!c.states.size) {
        c.done = true; c.accepted = false;
        c.note = 'Keine Folgezustände – der Automat bleibt stecken.';
      }
      return c;
    },
    step(run, c) {
      const sym = run.tokens[c.pos], used = new Set(), next = new Set();
      for (const r of run.ctx.rules) {
        if (c.states.has(r.from) && r.sym === sym) { next.add(r.to); used.add(r.tid); }
      }
      return this.check(run, { pos: c.pos + 1, states: closure(run.ctx, next, used), used });
    },
  },

  transducer: {
    init(run) {
      const s = run.ctx.starts[0];
      const out = run.ctx.kind === 'moore' ? [byId(s)?.output ?? ''] : [];
      return this.check(run, { state: s, pos: 0, out, used: new Set() });
    },
    check(run, c) {
      c.active = new Set([c.state]);
      if (c.pos === run.tokens.length) {
        c.done = true; c.accepted = null;
      } else if (!run.ctx.rules.some(r => r.from === c.state && r.sym === run.tokens[c.pos])) {
        c.done = true; c.accepted = false;
        c.note = `Kein Übergang für (${nameOf(c.state)}, ${run.tokens[c.pos]}).`;
      }
      return c;
    },
    step(run, c) {
      const sym = run.tokens[c.pos];
      const rs = run.ctx.rules.filter(r => r.from === c.state && r.sym === sym);
      const r = rs[0];
      const o = run.ctx.kind === 'moore' ? (byId(r.to)?.output ?? '') : r.out;
      const next = { state: r.to, pos: c.pos + 1, out: [...c.out, o], used: new Set([r.tid]) };
      if (rs.length > 1) next.note = 'Achtung: nicht deterministisch – erste passende Regel gewählt.';
      return this.check(run, next);
    },
  },

  pda: {
    key(x) { return x.s + '|' + x.pos + '|' + x.stack.join('\u0001'); },
    init(run) {
      run.seen = new Set();
      const confs = run.ctx.starts.map(s => ({ s, pos: 0, stack: [run.ctx.stackStart], parent: null }));
      confs.forEach(x => run.seen.add(this.key(x)));
      return this.check(run, { confs, used: new Set() });
    },
    isAcc(run, x) {
      return x.pos === run.tokens.length &&
        (run.ctx.acceptMode === 'empty' ? x.stack.length === 0 : run.ctx.acc.has(x.s));
    },
    check(run, c) {
      c.active = new Set(c.confs.map(x => x.s));
      const acc = c.confs.find(x => this.isAcc(run, x));
      if (acc) { c.done = true; c.accepted = true; c.acceptConf = acc; }
      else if (!c.confs.length) {
        c.done = true; c.accepted = false;
        c.note = 'Keine weitere Konfiguration erreichbar.';
      }
      return c;
    },
    step(run, c) {
      const next = [], used = new Set();
      let cut = false;
      for (const x of c.confs) {
        for (const r of run.ctx.rules) {
          if (r.from !== x.s) continue;
          let pos = x.pos;
          if (r.sym !== EPS) {
            if (pos >= run.tokens.length || run.tokens[pos] !== r.sym) continue;
            pos++;
          }
          let rest = x.stack;
          if (r.pop !== EPS) {
            if (x.stack[0] !== r.pop) continue;
            rest = x.stack.slice(1);
          }
          const stack = r.pushSyms.concat(rest);
          used.add(r.tid);
          if (stack.length > 200) { cut = true; continue; }
          const y = { s: r.to, pos, stack, parent: x };
          const k = this.key(y);
          if (run.seen.has(k)) continue;
          run.seen.add(k);
          if (next.length >= 2000) { cut = true; continue; }
          next.push(y);
        }
      }
      const res = { confs: next, used };
      if (cut) res.note = 'Suche begrenzt (Kellerhöhe ≤ 200, ≤ 2000 Konfigurationen pro Schritt).';
      return this.check(run, res);
    },
  },

  tm: {
    init(run) {
      const tape = new Map();
      run.tokens.forEach((t, i) => { if (t !== BLANK) tape.set(i, t); });
      return this.check(run, { state: run.ctx.starts[0], tape, head: 0, n: 0, used: new Set() });
    },
    check(run, c) {
      c.active = new Set([c.state]);
      if (run.ctx.acc.has(c.state)) {
        c.done = true; c.accepted = true;
        c.note = (c.note ? c.note + ' ' : '') + 'Endzustand erreicht – die Maschine hält.';
      } else {
        const sym = c.tape.get(c.head) ?? BLANK;
        if (!run.ctx.rules.some(r => r.from === c.state && r.read === sym)) {
          c.done = true; c.accepted = false;
          c.note = `Hält ohne Endzustand: kein Übergang für (${nameOf(c.state)}, ${sym}).`;
        }
      }
      return c;
    },
    step(run, c) {
      const sym = c.tape.get(c.head) ?? BLANK;
      const rs = run.ctx.rules.filter(r => r.from === c.state && r.read === sym);
      const r = rs[0];
      const tape = new Map(c.tape);
      if (r.write === BLANK) tape.delete(c.head); else tape.set(c.head, r.write);
      const head = c.head + (r.dir === 'R' ? 1 : r.dir === 'L' ? -1 : 0);
      const next = { state: r.to, tape, head, n: c.n + 1, used: new Set([r.tid]) };
      if (rs.length > 1) next.note = 'Achtung: nicht deterministisch – erste passende Regel gewählt.';
      return this.check(run, next);
    },
  },
};

function engineFor(kind) {
  if (kind === 'dfa' || kind === 'nfa') return ENGINES.fa;
  if (kind === 'mealy' || kind === 'moore') return ENGINES.transducer;
  return ENGINES[kind];
}

function newRun(ctx, tokens) {
  const run = { ctx, tokens, steps: [], idx: 0, aborted: false };
  run.steps.push(engineFor(ctx.kind).init(run));
  return run;
}

function stepRun(run) {
  if (run.idx < run.steps.length - 1) { run.idx++; return true; }
  const c = run.steps[run.idx];
  if (c.done) return false;
  run.steps.push(engineFor(run.ctx.kind).step(run, c));
  run.idx++;
  return true;
}

function runToEnd(run) {
  run.idx = run.steps.length - 1;
  const limit = RUN_LIMIT[run.ctx.kind] ?? 10000;
  let n = 0;
  while (!run.steps[run.idx].done && n < limit) { stepRun(run); n++; }
  run.aborted = !run.steps[run.idx].done;
  return run.steps[run.idx];
}

function outputOf(c) { return joinSyms((c.out || []).filter(Boolean)); }

function verdictOf(run) {
  const c = run.steps[run.idx];
  const last = run.idx === run.steps.length - 1;
  if (!c.done) {
    return run.aborted && last
      ? { cls: 'warn', text: `⚠ Abbruch nach ${run.idx} Schritten (Endlosschleife?)` }
      : { cls: 'run', text: `Schritt ${run.idx} …` };
  }
  if (!KINDS[run.ctx.kind].acceptor) {
    return c.accepted === false
      ? { cls: 'bad', text: '✘ kein Übergang – Abbruch' }
      : { cls: 'ok', text: `✔ Ausgabe: ${outputOf(c) || 'ε'}` };
  }
  return c.accepted ? { cls: 'ok', text: '✔ akzeptiert' } : { cls: 'bad', text: '✘ abgelehnt' };
}

function inputTapeHtml(tokens, pos) {
  if (!tokens.length) return `<span class="tape"><span class="cell head">ε</span></span>`;
  let h = '<span class="tape">';
  tokens.forEach((t, i) => {
    h += `<span class="cell ${i < pos ? 'done' : i === pos ? 'head' : ''}">${esc(t)}</span>`;
  });
  if (pos >= tokens.length) h += `<span class="cell head end">⊣</span>`;
  return h + '</span>';
}

function simViewHtml(run) {
  const c = run.steps[run.idx], k = run.ctx.kind;
  let h = `<div class="sim-row"><span class="muted">Schritt ${run.idx}</span>`;

  if (k === 'tm') {
    const keys = [...c.tape.keys()];
    let lo = Math.min(c.head, 0, ...keys) - 2, hi = Math.max(c.head, run.tokens.length - 1, ...keys) + 2;
    if (hi - lo > 60) { lo = c.head - 30; hi = c.head + 30; }
    h += '<span class="tape">';
    for (let i = lo; i <= hi; i++) {
      h += `<span class="cell ${i === c.head ? 'head' : ''}">${esc(c.tape.get(i) ?? BLANK)}</span>`;
    }
    h += '</span>';
    const kmin = Math.min(c.head, ...keys), kmax = Math.max(c.head, ...keys);
    const left = [], right = [];
    for (let i = kmin; i <= kmax; i++) (i < c.head ? left : right).push(c.tape.get(i) ?? BLANK);
    h += `<span>Konfiguration: <code>${esc(joinSyms(left))} <b>${esc(nameOf(c.state))}</b> ${esc(joinSyms(right))}</code></span>`;
  } else if (k === 'pda') {
    h += inputTapeHtml(run.tokens, -1);
    h += `<span class="muted">Akzeptanz durch ${run.ctx.acceptMode === 'empty' ? 'leeren Keller' : 'Endzustand'}</span>`;
  } else {
    h += inputTapeHtml(run.tokens, c.pos);
    const names = [...c.active].map(nameOf);
    h += k === 'nfa'
      ? `<span>Aktuelle Zustandsmenge: <b>${esc(setStr(names))}</b></span>`
      : `<span>Zustand: <b>${esc(names.join(', ') || '∅')}</b></span>`;
    if (k === 'mealy' || k === 'moore') h += `<span>Ausgabe: <code>${esc(outputOf(c) || 'ε')}</code></span>`;
  }
  h += '</div>';

  if (k === 'pda') {
    const fmt = x => `(${nameOf(x.s)}, ${joinSyms(run.tokens.slice(x.pos)) || 'ε'}, ${joinSyms(x.stack) || 'ε'})`;
    if (c.acceptConf) {
      const path = [];
      for (let x = c.acceptConf; x; x = x.parent) path.unshift(fmt(x));
      h += `<div class="path"><b>Akzeptierender Lauf:</b> ${path.map(p => `<code>${esc(p)}</code>`).join(' ⊢ ')}</div>`;
    } else {
      const shown = c.confs.slice(0, 12).map(x => `<code>${esc(fmt(x))}</code>`).join(' ');
      const more = c.confs.length > 12 ? ` <span class="muted">… und ${c.confs.length - 12} weitere</span>` : '';
      h += `<div class="confs"><span class="muted">${c.confs.length} neue Konfiguration(en) (Zustand, Resteingabe, Keller):</span> ${shown}${more}</div>`;
    }
  }
  if (c.note) h += `<div class="sim-note">${esc(c.note)}</div>`;
  if (run.aborted && run.idx === run.steps.length - 1 && !c.done) {
    h += `<div class="sim-note">Nach ${run.idx} Schritten abgebrochen. Mit ▶ kann weiter simuliert werden.</div>`;
  }
  return h;
}

function renderSim() {
  const auto = isAuto();
  simbar.hidden = !auto;
  if (!auto) return;
  if (!sim) {
    simVerdict.className = '';
    simVerdict.textContent = '';
    simView.innerHTML = '<span class="muted">Wort eingeben, dann ▶ Schritt oder ⏭ Ausführen. ' +
      'Mit den Pfeiltasten ← → lässt sich Schritt für Schritt simulieren.</span>';
    return;
  }
  const v = verdictOf(sim);
  simVerdict.className = 'verdict ' + v.cls;
  simVerdict.textContent = v.text;
  simView.innerHTML = simViewHtml(sim);
}

function invalidateSim() {
  if (!sim) return;
  sim = null;
  renderSim();
}

function simStart() {
  const ctx = buildCtx();
  if (!ctx.starts.length) { status('Kein Startzustand festgelegt.'); return false; }
  sim = newRun(ctx, tokenizeWord(simWord.value, ctx));
  return true;
}
function simStep() {
  if (!isAuto()) return;
  if (!sim) { if (!simStart()) return; } else stepRun(sim);
  renderSim(); render();
}
function simBack() {
  if (!sim || sim.idx === 0) return;
  sim.idx--;
  renderSim(); render();
}
function simRunAll() {
  if (!isAuto()) return;
  if (!sim && !simStart()) return;
  runToEnd(sim);
  renderSim(); render();
}
function simReset() { sim = null; renderSim(); render(); }

/* =========================================================
   Automaten: Prüfung & formale Definition
   ========================================================= */

function analyze(ctx) {
  const k = model.kind, out = [];
  const E = m => out.push({ lvl: 'err', m }), W = m => out.push({ lvl: 'warn', m });
  const sts = realStates();
  if (!sts.length) { W('Noch keine Zustände vorhanden.'); return out; }

  if (!ctx.starts.length) E('Kein Startzustand festgelegt.');
  else if (ctx.starts.length > 1 && k !== 'nfa') E('Mehrere Startzustände – das ist nur beim NEA erlaubt.');
  for (const e of ctx.errors) E(e.msg);
  if (KINDS[k].acceptor && !ctx.acc.size) W('Keine Endzustände (F = ∅) – es wird kein Wort akzeptiert.');
  if (k === 'moore') for (const s of sts) if (!String(s.output ?? '').trim()) W(`Zustand ${s.name} hat keine Ausgabe.`);

  if (splitList(model.sigma).length && k !== 'tm') {
    const bad = new Set();
    for (const r of ctx.rules) if (r.sym !== EPS && !ctx.sigma.has(r.sym)) bad.add(r.sym);
    for (const b of bad) W(`Symbol „${b}“ ist nicht in Σ enthalten.`);
  }

  if (k === 'dfa' || k === 'mealy' || k === 'moore') {
    if (ctx.rules.some(r => r.sym === EPS)) E('ε-Übergänge sind in deterministischen Automaten nicht erlaubt.');
    const missing = [];
    for (const s of sts) {
      for (const a of ctx.sigma) {
        const rs = ctx.rules.filter(r => r.from === s.id && r.sym === a);
        const n = k === 'mealy' ? rs.length : new Set(rs.map(r => r.to)).size;
        if (n > 1) E(`Nicht deterministisch: δ(${s.name}, ${a}) hat ${n} Möglichkeiten.`);
        if (n === 0) missing.push(`δ(${s.name}, ${a})`);
      }
    }
    if (missing.length) {
      W(`Unvollständig – nicht definiert: ${missing.slice(0, 8).join(', ')}${missing.length > 8 ? ` … (+${missing.length - 8})` : ''}.` +
        (k === 'dfa' ? ' Fehlende Übergänge führen in einen impliziten Fangzustand.' : ''));
    }
  }
  if (k === 'tm') {
    const seen = new Map();
    for (const r of ctx.rules) {
      const key = r.from + '|' + r.read;
      seen.set(key, (seen.get(key) || 0) + 1);
      if (seen.get(key) === 2) W(`Nicht deterministisch: mehrere Regeln für δ(${nameOf(r.from)}, ${r.read}).`);
    }
  }

  // Erreichbarkeit
  if (ctx.starts.length) {
    const reach = new Set(ctx.starts), q = [...ctx.starts];
    while (q.length) {
      const id = q.pop();
      for (const r of ctx.rules) if (r.from === id && !reach.has(r.to)) { reach.add(r.to); q.push(r.to); }
    }
    const un = sts.filter(s => !reach.has(s.id)).map(s => s.name);
    if (un.length) W(`Nicht erreichbar: ${un.join(', ')}`);
  }
  return out;
}

function checksHtml(ctx) {
  const list = analyze(ctx);
  if (!list.length) {
    const extra = model.kind === 'dfa' ? ' Der DEA ist deterministisch und vollständig.' : '';
    return `<div class="ok-msg">✔ Keine Probleme gefunden.${extra}</div>`;
  }
  return '<ul class="checks">' + list.map(x => `<li class="${x.lvl}">${esc(x.m)}</li>`).join('') + '</ul>';
}

function definitionHtml(ctx) {
  const k = model.kind;
  const sts = realStates();
  const Q = setStr(sts.map(s => s.name));
  const sigma = [...ctx.sigma];
  const sigmaNote = splitList(model.sigma).length ? '' : ' <span class="muted">(abgeleitet)</span>';
  const starts = ctx.starts.map(nameOf);
  const F = setStr(sts.filter(s => s.accepting).map(s => s.name));
  const q0 = starts.length > 1 ? `S = ${setStr(starts)}` : `q₀ = ${starts[0] ?? '–'}`;
  const lines = [];

  if (k === 'dfa' || k === 'nfa') {
    lines.push(`M = (Q, Σ, δ, ${starts.length > 1 ? 'S' : 'q₀'}, F)`);
  } else if (k === 'pda') {
    lines.push(`M = (Q, Σ, Γ, δ, q₀, ${ctx.stackStart}, F)`);
  } else if (k === 'tm') {
    lines.push(`M = (Q, Σ, Γ, δ, q₀, ${BLANK}, F)`);
  } else {
    lines.push(`M = (Q, Σ, Ω, δ, λ, q₀)`);
  }
  lines.push(`Q = ${esc(Q)}`);
  lines.push(`Σ = ${esc(setStr(sigma))}${sigmaNote}`);
  if (ctx.gamma) lines.push(`Γ = ${esc(setStr([...ctx.gamma]))}`);
  if (k === 'mealy') lines.push(`Ω = ${esc(setStr([...new Set(ctx.rules.map(r => r.out).filter(Boolean))]))}`);
  if (k === 'moore') lines.push(`Ω = ${esc(setStr([...new Set(sts.map(s => String(s.output ?? '')).filter(Boolean))]))}`);
  lines.push(esc(q0));
  if (KINDS[k].acceptor) lines.push(`F = ${esc(F)}`);
  if (k === 'pda') lines.push(`Akzeptanz durch ${ctx.acceptMode === 'empty' ? 'leeren Keller' : 'Endzustand'}`);

  let h = `<div class="defs">${lines.join('<br>')}</div>`;

  if (k === 'pda' || k === 'tm') {
    if (!ctx.rules.length) return h;
    const items = ctx.rules.map(r => k === 'pda'
      ? `δ(${nameOf(r.from)}, ${r.sym}, ${r.pop}) ∋ (${nameOf(r.to)}, ${joinSyms(r.pushSyms) || EPS})`
      : `δ(${nameOf(r.from)}, ${r.read}) = (${nameOf(r.to)}, ${r.write}, ${r.dir})`);
    return h + `<div class="defs">${items.map(i => `<code>${esc(i)}</code>`).join('<br>')}</div>`;
  }

  // Übergangstabelle
  const cols = [...sigma];
  if (k === 'nfa' && ctx.rules.some(r => r.sym === EPS)) cols.push(EPS);
  if (!sts.length || !cols.length) return h;
  let t = '<div class="tablewrap"><table class="deftable"><tr><th>δ</th>' +
    cols.map(c => `<th>${esc(c)}</th>`).join('') + (k === 'moore' ? '<th>λ</th>' : '') + '</tr>';
  for (const s of sts) {
    const mark = (s.start ? '→' : '') + (s.accepting && KINDS[k].acceptor ? '*' : '');
    t += `<tr><th>${esc(mark + s.name)}</th>`;
    for (const a of cols) {
      const rs = ctx.rules.filter(r => r.from === s.id && r.sym === a);
      let cell;
      if (k === 'nfa') cell = esc(setStr([...new Set(rs.map(r => nameOf(r.to)))]));
      else if (k === 'mealy') cell = rs.length ? esc(rs.map(r => `${nameOf(r.to)}/${r.out || EPS}`).join(', ')) : '–';
      else {
        const names = [...new Set(rs.map(r => nameOf(r.to)))];
        cell = !names.length ? '–' : names.length === 1 ? esc(names[0]) : `<span class="err">${esc(names.join(', '))}</span>`;
      }
      t += `<td>${cell}</td>`;
    }
    if (k === 'moore') t += `<td>${esc(s.output ?? '')}</td>`;
    t += '</tr>';
  }
  return h + t + '</table></div><div class="muted" style="font-size:12px">→ Startzustand, * Endzustand</div>';
}

/* =========================================================
   Automaten: Konstruktionen
   ========================================================= */

function groupEdges(edges) {
  const map = new Map();
  for (const e of edges) {
    const key = e.from + '>' + e.to;
    if (!map.has(key)) map.set(key, { id: uid('t'), from: e.from, to: e.to, syms: [] });
    if (!map.get(key).syms.includes(e.sym)) map.get(key).syms.push(e.sym);
  }
  return [...map.values()].map(({ syms, ...t }) => ({ ...t, label: syms.join(', ') }));
}

/** Zustände spaltenweise nach BFS-Tiefe vom Start aus anordnen */
function layoutStates(states, transitions) {
  const adj = new Map(states.map(s => [s.id, []]));
  for (const t of transitions) adj.get(t.from)?.push(t.to);
  const layer = new Map();
  const q = states.filter(s => s.start).map(s => s.id);
  q.forEach(id => layer.set(id, 0));
  while (q.length) {
    const id = q.shift();
    for (const n of adj.get(id)) if (!layer.has(n)) { layer.set(n, layer.get(id) + 1); q.push(n); }
  }
  const maxL = Math.max(0, ...layer.values());
  const cols = {};
  for (const s of states) {
    const L = layer.has(s.id) ? layer.get(s.id) : maxL + 1;
    (cols[L] ||= []).push(s);
  }
  for (const [L, col] of Object.entries(cols)) {
    col.forEach((s, i) => {
      s.x = 160 + Number(L) * 210;
      s.y = snapToGrid(260 + (i - (col.length - 1) / 2) * 150);
    });
  }
}

function replaceModel(m, msg) {
  pushUndo();
  model = normalizeModel(m);
  selected = null;
  nameInput.value = model.name;
  changed();
  fit();
  if (msg) status(msg + ' – Rückgängig mit Strg+Z');
}

function powersetConstruction() {
  const ctx = buildCtx();
  if (!ctx.starts.length) return status('Kein Startzustand festgelegt.');
  const sigma = [...ctx.sigma];
  if (!sigma.length) return status('Das Eingabealphabet ist leer.');
  const order = new Map(model.states.map((s, i) => [s.id, i]));
  const subsets = [], index = new Map();
  const add = set => {
    const ids = [...set].sort((a, b) => order.get(a) - order.get(b));
    const key = ids.join(',');
    if (!index.has(key)) {
      if (subsets.length >= 300) throw new Error('Zu viele Teilmengen (> 300).');
      index.set(key, subsets.length);
      subsets.push(ids);
    }
    return index.get(key);
  };
  const edges = [];
  try {
    add(closure(ctx, new Set(ctx.starts)));
    for (let i = 0; i < subsets.length; i++) {
      for (const a of sigma) {
        const next = new Set();
        for (const r of ctx.rules) if (r.sym === a && subsets[i].includes(r.from)) next.add(r.to);
        edges.push({ from: 'd' + i, to: 'd' + add(closure(ctx, next)), sym: a });
      }
    }
  } catch (e) { alert(e.message); return; }

  const states = subsets.map((ids, i) => ({
    id: 'd' + i, type: 'state', activities: '', x: 0, y: 0,
    name: ids.length ? '{' + ids.map(nameOf).join(',') + '}' : '∅',
    start: i === 0, accepting: ids.some(id => ctx.acc.has(id)),
  }));
  const transitions = groupEdges(edges);
  layoutStates(states, transitions);
  replaceModel({ ...model, kind: 'dfa', name: model.name + ' (DEA)', sigma: sigma.join(', '), states, transitions },
    `Potenzmengenkonstruktion: ${states.length} Zustände`);
}

function minimizeDfa() {
  const ctx = buildCtx();
  if (ctx.starts.length !== 1) return status('Genau ein Startzustand nötig.');
  const sigma = [...ctx.sigma];
  const delta = new Map();
  for (const r of ctx.rules) {
    if (r.sym === EPS) return status('ε-Übergänge sind im DEA nicht erlaubt.');
    const m = delta.get(r.from) || new Map();
    if (m.has(r.sym) && m.get(r.sym) !== r.to) return status('Der Automat ist nicht deterministisch.');
    m.set(r.sym, r.to);
    delta.set(r.from, m);
  }
  const TRAP = '__trap';
  const go = (id, a) => id === TRAP ? TRAP : (delta.get(id)?.get(a) ?? TRAP);

  const reach = [ctx.starts[0]], seen = new Set(reach);
  for (let i = 0; i < reach.length; i++) {
    for (const a of sigma) {
      const n = go(reach[i], a);
      if (!seen.has(n)) { seen.add(n); reach.push(n); }
    }
  }

  // Verfeinerung der Partition (Äquivalenzklassen)
  let block = new Map(reach.map(id => [id, ctx.acc.has(id) ? 1 : 0]));
  let count = new Set(block.values()).size;
  for (;;) {
    const sigs = new Map(), nb = new Map();
    for (const id of reach) {
      const sig = block.get(id) + '|' + sigma.map(a => block.get(go(id, a))).join(',');
      if (!sigs.has(sig)) sigs.set(sig, sigs.size);
      nb.set(id, sigs.get(sig));
    }
    block = nb;
    if (sigs.size === count) break;
    count = sigs.size;
  }

  const groups = new Map();
  for (const id of reach) {
    const b = block.get(id);
    if (!groups.has(b)) groups.set(b, []);
    groups.get(b).push(id);
  }
  const keep = [...groups.entries()].filter(([, ids]) => !(ids.length === 1 && ids[0] === TRAP));
  if (keep.length === realStates().length) return status('Der DEA ist bereits minimal.');

  const newId = new Map(), states = [];
  keep.forEach(([b, ids], i) => {
    const real = ids.filter(id => id !== TRAP).map(byId);
    states.push({
      id: 'm' + i, type: 'state', activities: '',
      name: real.length === 1 ? real[0].name : '[' + real.map(s => s.name).join(',') + ']',
      x: snapToGrid(real.reduce((v, s) => v + s.x, 0) / real.length),
      y: snapToGrid(real.reduce((v, s) => v + s.y, 0) / real.length),
      start: ids.includes(ctx.starts[0]),
      accepting: real.some(s => ctx.acc.has(s.id)),
    });
    newId.set(b, 'm' + i);
  });
  const edges = [];
  for (const [b, ids] of keep) {
    for (const a of sigma) {
      const tb = block.get(go(ids[0], a));
      if (newId.has(tb)) edges.push({ from: newId.get(b), to: newId.get(tb), sym: a });
    }
  }
  const transitions = groupEdges(edges);
  // Bei zusammengelegten Zuständen ggf. überlappende Positionen neu anordnen
  const pos = new Set(states.map(s => s.x + ',' + s.y));
  if (pos.size < states.length) layoutStates(states, transitions);
  replaceModel({ ...model, name: model.name + ' (minimal)', states, transitions },
    `Minimierung: ${realStates().length} → ${states.length} Zustände`);
}

function completeDfa() {
  const ctx = buildCtx();
  const sigma = [...ctx.sigma];
  if (!sigma.length) return status('Das Eingabealphabet ist leer.');
  const sts = realStates();
  const missing = new Map();
  for (const s of sts) for (const a of sigma) {
    if (!ctx.rules.some(r => r.from === s.id && r.sym === a)) {
      if (!missing.has(s.id)) missing.set(s.id, []);
      missing.get(s.id).push(a);
    }
  }
  if (!missing.size) return status('Der Automat ist bereits vollständig.');
  pushUndo();
  const trap = {
    id: uid('s'), type: 'state', name: '⊥', activities: '', start: false, accepting: false,
    x: snapToGrid(sts.reduce((v, s) => v + s.x, 0) / sts.length),
    y: snapToGrid(Math.max(...sts.map(s => s.y)) + 170),
  };
  model.states.push(trap);
  for (const [from, syms] of missing) model.transitions.push({ id: uid('t'), from, to: trap.id, label: syms.join(', ') });
  model.transitions.push({ id: uid('t'), from: trap.id, to: trap.id, label: sigma.join(', ') });
  changed();
  status('Fangzustand ⊥ hinzugefügt – Rückgängig mit Strg+Z');
}

/* ---------------- Beispiele ---------------- */

function exampleFor(kind) {
  const S = (id, name, x, y, o = {}) => ({ id, type: 'state', name, x, y, activities: '', ...o });
  const T = (id, from, to, label) => ({ id, from, to, label });
  switch (kind) {
    case 'dfa': return {
      word: 'abaa',
      model: { name: 'DEA: gerade Anzahl a', kind, sigma: 'a, b',
        states: [S('q0', 'q0', 200, 220, { start: true, accepting: true }), S('q1', 'q1', 440, 220)],
        transitions: [T('t0', 'q0', 'q1', 'a'), T('t1', 'q1', 'q0', 'a'), T('t2', 'q0', 'q0', 'b'), T('t3', 'q1', 'q1', 'b')] },
    };
    case 'nfa': return {
      word: 'abab',
      model: { name: 'NEA: Wörter, die auf ab enden', kind, sigma: 'a, b',
        states: [S('q0', 'q0', 200, 220, { start: true }), S('q1', 'q1', 420, 220), S('q2', 'q2', 640, 220, { accepting: true })],
        transitions: [T('t0', 'q0', 'q0', 'a, b'), T('t1', 'q0', 'q1', 'a'), T('t2', 'q1', 'q2', 'b')] },
    };
    case 'pda': return {
      word: 'aabb',
      model: { name: 'Kellerautomat: aⁿbⁿ', kind, sigma: 'a, b', stackStart: '#', pdaAccept: 'final',
        states: [S('q0', 'q0', 200, 220, { start: true }), S('q1', 'q1', 460, 220), S('q2', 'q2', 460, 420, { accepting: true })],
        transitions: [
          T('t0', 'q0', 'q0', 'a, # / A#\na, A / AA'),
          T('t1', 'q0', 'q1', 'b, A / ε'),
          T('t2', 'q1', 'q1', 'b, A / ε'),
          T('t3', 'q1', 'q2', 'ε, # / #'),
          T('t4', 'q0', 'q2', 'ε, # / #'),
        ] },
    };
    case 'tm': return {
      word: '1011',
      model: { name: 'Turingmaschine: Binärzahl + 1', kind, sigma: '0, 1',
        states: [S('q0', 'q0', 200, 220, { start: true }), S('q1', 'q1', 460, 220), S('q2', 'q2', 460, 430, { accepting: true })],
        transitions: [
          T('t0', 'q0', 'q0', '0 / 0, R\n1 / 1, R'),
          T('t1', 'q0', 'q1', '□ / □, L'),
          T('t2', 'q1', 'q1', '1 / 0, L'),
          T('t3', 'q1', 'q2', '0 / 1, N\n□ / 1, N'),
        ] },
    };
    case 'mealy': return {
      word: '0011101',
      model: { name: 'Mealy: Flankenerkennung', kind, sigma: '0, 1',
        states: [S('q0', 'q0', 200, 220, { start: true }), S('q1', 'q1', 460, 220)],
        transitions: [T('t0', 'q0', 'q0', '0 / 0'), T('t1', 'q0', 'q1', '1 / 1'), T('t2', 'q1', 'q1', '1 / 0'), T('t3', 'q1', 'q0', '0 / 1')] },
    };
    case 'moore': return {
      word: '1101',
      model: { name: 'Moore: Parität der Einsen', kind, sigma: '0, 1',
        states: [S('q0', 'q0', 200, 220, { start: true, output: '0' }), S('q1', 'q1', 460, 220, { output: '1' })],
        transitions: [T('t0', 'q0', 'q0', '0'), T('t1', 'q0', 'q1', '1'), T('t2', 'q1', 'q1', '0'), T('t3', 'q1', 'q0', '1')] },
    };
  }
  return null;
}

function loadExample() {
  const ex = exampleFor(model.kind);
  if (!ex) return;
  if (realStates().length && !confirm('Aktuellen Automaten durch ein Beispiel ersetzen?\n(Rückgängig ist möglich.)')) return;
  replaceModel(ex.model, 'Beispiel geladen');
  simWord.value = ex.word;
  persist();
}

/* ---------------- Diagrammtyp wechseln ---------------- */

function setKind(k) {
  if (k === model.kind) return;
  pushUndo();
  const wasAuto = isAuto();
  model.kind = k;
  if (!wasAuto && isAuto()) {
    // UML-Pseudozustände → Start-/Endmarkierungen
    const pseudo = new Set(model.states.filter(s => s.type !== 'state').map(s => s.id));
    for (const t of model.transitions) {
      const a = byId(t.from), b = byId(t.to);
      if (a?.type === 'initial' && b?.type === 'state') b.start = true;
      if (b?.type === 'final' && a?.type === 'state') a.accepting = true;
    }
    model.states = model.states.filter(s => !pseudo.has(s.id));
    model.transitions = model.transitions.filter(t => !pseudo.has(t.from) && !pseudo.has(t.to));
  } else if (wasAuto && !isAuto()) {
    for (const s of [...model.states]) {
      if (s.start) {
        const p = { id: uid('s'), type: 'initial', name: '', x: s.x - 130, y: s.y, activities: '' };
        model.states.push(p);
        model.transitions.push({ id: uid('t'), from: p.id, to: s.id, label: '' });
      }
      if (s.accepting) {
        const p = { id: uid('s'), type: 'final', name: '', x: s.x, y: s.y + 110, activities: '' };
        model.states.push(p);
        model.transitions.push({ id: uid('t'), from: s.id, to: p.id, label: '' });
      }
      delete s.start; delete s.accepting;
    }
  }
  selected = null;
  batchResults = null;
  changed();
  status('Diagrammtyp: ' + KINDS[k].label);
}

function updateKindUi() {
  const auto = isAuto();
  document.body.classList.toggle('auto', auto);
  kindSelect.value = model.kind;
  const stateBtn = document.querySelector('#tools [data-mode="state"]');
  stateBtn.textContent = auto ? '○ Zustand' : '▭ Zustand';
  if (auto && (mode === 'initial' || mode === 'final')) setMode('select');
  renderSim();
}

/* ---------------- Änderungen / Verlauf ---------------- */

function changed() {
  sim = null;
  updateKindUi();
  render();
  renderPanel();
  persist();
  updateButtons();
}

function pushUndo(snap = snapshot()) {
  undoStack.push(snap);
  if (undoStack.length > 200) undoStack.shift();
  redoStack.length = 0;
  updateButtons();
}

function restore(json) {
  model = normalizeModel(JSON.parse(json));
  if (selected && !(selected.kind === 'state' ? byId(selected.id)
      : model.transitions.find(t => t.id === selected.id))) selected = null;
  nameInput.value = model.name;
  changed();
}

function undo() {
  if (!undoStack.length) return;
  redoStack.push(snapshot());
  restore(undoStack.pop());
}

function redo() {
  if (!redoStack.length) return;
  undoStack.push(snapshot());
  restore(redoStack.pop());
}

function updateButtons() {
  document.getElementById('btnUndo').disabled = !undoStack.length;
  document.getElementById('btnRedo').disabled = !redoStack.length;
}

function persist() {
  try { localStorage.setItem(STORAGE_KEY, JSON.stringify({ model, view, word: simWord.value })); } catch { /* egal */ }
}

/* ---------------- Aktionen ---------------- */

function nextStateName() {
  const names = new Set(model.states.map(s => s.name));
  let i = isAuto() ? 0 : 1;
  const prefix = isAuto() ? 'q' : 'Zustand ';
  while (names.has(prefix + i)) i++;
  return prefix + i;
}

function addNode(type, p) {
  pushUndo();
  const n = {
    id: uid('s'), type, name: type === 'state' ? nextStateName() : '',
    x: snapToGrid(p.x), y: snapToGrid(p.y), activities: '',
  };
  if (isAuto()) {
    n.type = 'state';
    n.name = nextStateName();
    n.start = !realStates().some(s => s.start);
    n.accepting = false;
    if (model.kind === 'moore') n.output = '';
  }
  model.states.push(n);
  selected = { kind: 'state', id: n.id };
  changed();
  return n;
}

function addTransition(from, to) {
  const a = byId(from), b = byId(to);
  if (b.type === 'initial') return status('Ein Startzustand kann kein Ziel eines Übergangs sein.');
  if (a.type === 'final') return status('Von einem Endzustand gehen keine Übergänge aus.');
  pushUndo();
  const t = { id: uid('t'), from, to, label: '' };
  model.transitions.push(t);
  selected = { kind: 'transition', id: t.id };
  changed();
  focusPrimaryField();
}

function deleteSelected() {
  if (!selected) return;
  pushUndo();
  if (selected.kind === 'state') {
    model.states = model.states.filter(s => s.id !== selected.id);
    model.transitions = model.transitions.filter(t => t.from !== selected.id && t.to !== selected.id);
  } else {
    model.transitions = model.transitions.filter(t => t.id !== selected.id);
  }
  selected = null;
  changed();
}

function select(h) {
  const same = (h?.kind === selected?.kind) && (h?.id === selected?.id);
  selected = h;
  if (!same) { render(); renderPanel(); }
}

function setMode(m) {
  mode = m;
  svg.setAttribute('class', 'mode-' + m);
  document.querySelectorAll('#tools button').forEach(b =>
    b.classList.toggle('active', b.dataset.mode === m));
}

function toggleFlag(flag) {
  const s = selected?.kind === 'state' && byId(selected.id);
  if (!s || s.type !== 'state') return status('Zuerst einen Zustand auswählen.');
  if (flag === 'accepting' && !KINDS[model.kind].acceptor) return;
  pushUndo();
  if (flag === 'start' && !s.start && model.kind !== 'nfa') model.states.forEach(o => { o.start = false; });
  s[flag] = !s[flag];
  changed();
}

function fit() {
  const r = svg.getBoundingClientRect();
  if (!model.states.length) { view = { x: r.width / 2, y: r.height / 2, k: 1 }; applyView(); persist(); return; }
  const bb = world.getBBox();
  const pad = 60;
  let k = Math.min((r.width - 2 * pad) / bb.width, (r.height - 2 * pad) / bb.height, 1.5);
  k = Math.max(k, 0.2);
  view = {
    k,
    x: r.width / 2 - (bb.x + bb.width / 2) * k,
    y: r.height / 2 - (bb.y + bb.height / 2) * k,
  };
  applyView();
  persist();
}

let statusTimer;
function status(msg) {
  const s = document.getElementById('status');
  s.textContent = msg;
  s.classList.add('show');
  clearTimeout(statusTimer);
  statusTimer = setTimeout(() => s.classList.remove('show'), 2800);
}

/* ---------------- Eigenschaften-Panel ---------------- */

function field(labelText, input) {
  const l = document.createElement('label');
  l.textContent = labelText;
  l.appendChild(input);
  return l;
}

function info(text, cls = 'info') {
  const d = document.createElement('div');
  d.className = cls;
  d.textContent = text;
  return d;
}

/** Textfeld, das bei jeder Eingabe das Modell aktualisiert (ein Undo-Schritt pro Bearbeitung) */
function textInput(tag, value, onInput, attrs = {}) {
  const i = document.createElement(tag);
  i.value = value;
  Object.assign(i, attrs);
  i.addEventListener('focus', () => { pendingSnap = snapshot(); });
  i.addEventListener('input', () => { onInput(i.value); invalidateSim(); render(); persist(); });
  i.addEventListener('change', () => {
    if (pendingSnap && pendingSnap !== snapshot()) pushUndo(pendingSnap);
    pendingSnap = snapshot();
  });
  return i;
}

function selectInput(options, value, onChange) {
  const s = document.createElement('select');
  for (const [v, text] of options) {
    const o = document.createElement('option');
    o.value = v; o.textContent = text;
    s.appendChild(o);
  }
  s.value = value;
  s.addEventListener('change', () => { pushUndo(); onChange(s.value); changed(); });
  return s;
}

function checkInput(labelText, value, onChange) {
  const l = document.createElement('label');
  l.className = 'check';
  const c = document.createElement('input');
  c.type = 'checkbox';
  c.checked = !!value;
  c.addEventListener('change', () => { pushUndo(); onChange(c.checked); changed(); });
  l.appendChild(c);
  l.appendChild(document.createTextNode(labelText));
  return l;
}

function buttonRow(buttons) {
  const row = document.createElement('div');
  row.className = 'row';
  for (const [text, fn, cls, title] of buttons) {
    const b = document.createElement('button');
    b.textContent = text;
    if (cls) b.className = cls;
    if (title) b.title = title;
    b.addEventListener('click', fn);
    row.appendChild(b);
  }
  return row;
}

function section(title, open = true) {
  const d = document.createElement('details');
  d.open = openSections[title] ?? open;
  d.addEventListener('toggle', () => { openSections[title] = d.open; });
  const s = document.createElement('summary');
  s.textContent = title;
  d.appendChild(s);
  panel.appendChild(d);
  return d;
}

function helpHtml(auto) {
  return `<ul>
    <li><b>Doppelklick</b> auf freie Fläche: neuer Zustand</li>
    <li><kbd>Shift</kbd> + Ziehen von einem Zustand: Übergang</li>
    <li><b>Pfeil ziehen</b>: Pfeil biegen / Schleife drehen</li>
    <li>Ziehen auf freier Fläche: Ansicht verschieben</li>
    <li><b>Mausrad</b>: Zoomen</li>
    <li><b>Doppelklick</b> auf Element: bearbeiten</li>
    <li><kbd>Entf</kbd>: Auswahl löschen</li>
    <li><kbd>Strg</kbd>+<kbd>Z</kbd> / <kbd>Strg</kbd>+<kbd>Y</kbd>: Rückgängig / Wiederholen</li>
    ${auto
      ? `<li><kbd>V</kbd> <kbd>Z</kbd> <kbd>T</kbd>: Werkzeuge, <kbd>F</kbd>: Einpassen</li>
         <li><kbd>S</kbd> / <kbd>E</kbd>: Start- / Endzustand für Auswahl umschalten</li>
         <li><kbd>←</kbd> <kbd>→</kbd>: Simulationsschritt</li>`
      : `<li><kbd>V</kbd> <kbd>Z</kbd> <kbd>S</kbd> <kbd>E</kbd> <kbd>T</kbd>: Werkzeuge, <kbd>F</kbd>: Einpassen</li>`}
  </ul>
  <div class="info">Das Diagramm wird automatisch im Browser gespeichert.
  Mit „Speichern“ lädst du es als .json-Datei herunter.</div>`;
}

function renderPanel() {
  panel.innerHTML = '';
  if (!selected) {
    if (isAuto()) renderAutoOverview();
    else panel.innerHTML = `<h3>Zustandsdiagramm</h3>
      <div class="info">${model.states.length} Knoten · ${model.transitions.length} Übergänge</div>
      ${helpHtml(false)}
      <div class="info">Tipp: Oben links lässt sich der Diagrammtyp auf einen Automaten
      (DEA, NEA, Kellerautomat, Turingmaschine, Mealy, Moore) umstellen.</div>`;
    return;
  }

  if (selected.kind === 'state') return renderStatePanel(byId(selected.id));
  renderTransitionPanel(model.transitions.find(x => x.id === selected.id));
}

function renderStatePanel(s) {
  const auto = isAuto();
  const h = document.createElement('h3');
  h.textContent = auto || s.type === 'state' ? 'Zustand' : s.type === 'initial' ? 'Startzustand' : 'Endzustand';
  panel.appendChild(h);

  if (s.type === 'state') {
    const name = textInput('input', s.name, v => { s.name = v; });
    name.dataset.primary = '1';
    panel.appendChild(field('Name', name));
  }

  if (auto) {
    panel.appendChild(checkInput('Startzustand', s.start, v => {
      if (v && model.kind !== 'nfa') model.states.forEach(o => { o.start = false; });
      s.start = v;
    }));
    if (KINDS[model.kind].acceptor) {
      panel.appendChild(checkInput(model.kind === 'tm' ? 'Endzustand (akzeptierend, hält)' : 'Endzustand (akzeptierend)',
        s.accepting, v => { s.accepting = v; }));
    }
    if (model.kind === 'moore') {
      panel.appendChild(field('Ausgabe λ(q)', textInput('input', s.output ?? '', v => { s.output = v; }, { placeholder: 'z. B. 0' })));
    }
  } else {
    panel.appendChild(field('Typ', selectInput(
      [['state', 'Zustand'], ['initial', 'Startzustand'], ['final', 'Endzustand']],
      s.type, v => {
        s.type = v;
        if (v === 'state' && !s.name) s.name = nextStateName();
      })));

    if (s.type === 'state') {
      const act = textInput('textarea', s.activities || '', v => { s.activities = v; },
        { placeholder: 'entry / Licht an\ndo / warten\nexit / Licht aus' });
      panel.appendChild(field('Aktivitäten (optional, eine pro Zeile)', act));
    }
  }

  const ins = model.transitions.filter(t => t.to === s.id).length;
  const outs = model.transitions.filter(t => t.from === s.id).length;
  panel.appendChild(info(`${ins} eingehende · ${outs} ausgehende Übergänge`));
  panel.appendChild(buttonRow([['Löschen', deleteSelected, 'danger']]));
}

function renderTransitionPanel(t) {
  const h = document.createElement('h3');
  h.textContent = 'Übergang';
  panel.appendChild(h);

  if (isAuto()) {
    const help = LABEL_HELP[model.kind];
    const errBox = info('', 'info err');
    const showErr = () => {
      const errs = parseRules().errors.filter(e => e.tid === t.id);
      errBox.textContent = errs.map(e => '⚠ ' + e.msg).join('\n');
      errBox.style.whiteSpace = 'pre-line';
    };
    const ta = textInput('textarea', t.label, v => { t.label = v; showErr(); },
      { placeholder: help.ph, rows: 3, spellcheck: false });
    ta.classList.add('mono');
    ta.dataset.primary = '1';
    panel.appendChild(field('Beschriftung', ta));

    const syms = help.syms.map(sym => {
      const fn = () => {
        ta.focus();
        ta.setRangeText(sym, ta.selectionStart, ta.selectionEnd, 'end');
        ta.dispatchEvent(new Event('input'));
      };
      return [sym, fn, 'sym', `„${sym}“ einfügen`];
    });
    if (syms.length) {
      const row = buttonRow(syms);
      row.querySelectorAll('button').forEach(b => b.addEventListener('mousedown', e => e.preventDefault()));
      panel.appendChild(row);
    }
    panel.appendChild(info(help.help));
    panel.appendChild(errBox);
    showErr();
  } else {
    const label = textInput('input', t.label, v => { t.label = v; },
      { placeholder: 'ereignis [bedingung] / aktion' });
    label.dataset.primary = '1';
    panel.appendChild(field('Beschriftung', label));
  }

  const opts = model.states.map(s => [s.id, stateLabel(s)]);
  panel.appendChild(field('Von', selectInput(opts, t.from, v => { t.from = v; })));
  panel.appendChild(field('Nach', selectInput(opts, t.to, v => { t.to = v; })));

  const manual = t.bend != null || t.angle != null;
  panel.appendChild(info(manual
    ? 'Form: manuell gebogen. Pfeil mit der Maus ziehen, um ihn weiter anzupassen.'
    : 'Form: automatisch. Pfeil mit der Maus ziehen, um ihn selbst zu biegen' +
      (t.from === t.to ? ' (Schleife um den Zustand drehen).' : '.')));

  const btns = [];
  if (manual) btns.push(['Form automatisch', () => resetBend(t)]);
  if (t.from !== t.to) btns.push(['Richtung umkehren', () => { pushUndo(); [t.from, t.to] = [t.to, t.from]; if (t.bend) t.bend = -t.bend; changed(); }]);
  btns.push(['Löschen', deleteSelected, 'danger']);
  panel.appendChild(buttonRow(btns));
}

function renderAutoOverview() {
  const k = model.kind;
  const h = document.createElement('h3');
  h.textContent = KINDS[k].label;
  panel.appendChild(h);
  panel.appendChild(info(`${realStates().length} Zustände · ${model.transitions.length} Übergänge`));

  const defBox = document.createElement('div');
  const chkBox = document.createElement('div');
  const refresh = () => {
    const ctx = buildCtx();
    defBox.innerHTML = definitionHtml(ctx);
    chkBox.innerHTML = checksHtml(ctx);
  };

  // Einstellungen
  const set = section('Einstellungen');
  set.appendChild(field(k === 'tm' ? 'Eingabealphabet Σ (optional)' : 'Eingabealphabet Σ (optional, sonst abgeleitet)',
    textInput('input', model.sigma || '', v => { model.sigma = v; refresh(); }, { placeholder: 'z. B. a, b' })));
  if (k === 'pda') {
    set.appendChild(field('Kellerstartsymbol',
      textInput('input', model.stackStart ?? '#', v => { model.stackStart = v; refresh(); }, { placeholder: '#' })));
    set.appendChild(field('Akzeptanz durch', selectInput(
      [['final', 'Endzustand'], ['empty', 'leeren Keller']], model.pdaAccept || 'final', v => { model.pdaAccept = v; })));
  }

  section('Prüfung').appendChild(chkBox);
  section('Formale Definition').appendChild(defBox);
  refresh();

  // Werkzeuge
  const tools = section('Werkzeuge');
  const btns = [];
  if (k === 'nfa' || k === 'dfa') btns.push(['→ DEA (Potenzmengenkonstruktion)', powersetConstruction, '', 'NEA in äquivalenten DEA umwandeln']);
  if (k === 'dfa') {
    btns.push(['DEA minimieren', minimizeDfa, '', 'Äquivalente Zustände zusammenfassen, unerreichbare entfernen']);
    btns.push(['Vervollständigen (Fangzustand)', completeDfa, '', 'Fehlende Übergänge in einen Fangzustand ⊥ führen']);
  }
  btns.push(['Beispiel laden', loadExample, '', 'Beispielautomat für diesen Typ laden']);
  tools.appendChild(buttonRow(btns));

  // Mehrfachtest
  const batch = section(KINDS[k].acceptor ? 'Wörter testen' : 'Ausgaben berechnen', false);
  const ta = document.createElement('textarea');
  ta.className = 'mono';
  ta.placeholder = 'Ein Wort pro Zeile, ε für das leere Wort';
  ta.value = batchText;
  ta.spellcheck = false;
  ta.addEventListener('input', () => { batchText = ta.value; });
  batch.appendChild(field('Eingabewörter', ta));
  const res = document.createElement('div');
  const showRes = () => {
    if (!batchResults) { res.innerHTML = ''; return; }
    res.innerHTML = '<ul class="batch">' + batchResults.map(r =>
      `<li class="${r.cls}">${esc(r.word)} &nbsp;→&nbsp; ${esc(r.text)}</li>`).join('') + '</ul>';
  };
  batch.appendChild(buttonRow([['Alle testen', () => { batchResults = runBatch(batchText); showRes(); }]]));
  batch.appendChild(res);
  showRes();

  const help = section('Bedienung', false);
  const hd = document.createElement('div');
  hd.innerHTML = helpHtml(true);
  help.appendChild(hd);
}

function runBatch(text) {
  const ctx = buildCtx();
  if (!ctx.starts.length) return [{ word: '', cls: 'bad', text: 'Kein Startzustand festgelegt.' }];
  return text.split('\n').map(w => w.trim()).filter(Boolean).map(w => {
    const run = newRun(ctx, tokenizeWord(w, ctx));
    runToEnd(run);
    const v = verdictOf(run);
    return { word: w, cls: v.cls, text: v.text };
  });
}

function focusPrimaryField() {
  const f = panel.querySelector('[data-primary]');
  if (f) { f.focus(); f.select(); }
}

/* ---------------- Maus / Tastatur ---------------- */

function toWorld(e) {
  const r = svg.getBoundingClientRect();
  return { x: (e.clientX - r.left - view.x) / view.k, y: (e.clientY - r.top - view.y) / view.k };
}

function hitAt(clientX, clientY) {
  const target = document.elementFromPoint(clientX, clientY);
  const g = target?.closest?.('[data-kind]');
  return g ? { kind: g.dataset.kind, id: g.dataset.id } : null;
}

svg.addEventListener('pointerdown', e => {
  if (e.button !== 0 && e.button !== 1) return;
  if (document.activeElement && document.activeElement !== document.body) document.activeElement.blur();
  const p = toWorld(e);
  const h = hitAt(e.clientX, e.clientY);
  svg.setPointerCapture(e.pointerId);

  const startPan = () => {
    drag = { type: 'pan', sx: e.clientX, sy: e.clientY, vx: view.x, vy: view.y };
    svg.classList.add('panning');
  };

  if (e.button === 1) { e.preventDefault(); return startPan(); }

  if (h?.kind === 'state') {
    select(h);
    if (mode === 'transition' || e.shiftKey) {
      drag = { type: 'link', from: h.id, cur: p };
      render();
    } else {
      const s = byId(h.id);
      drag = { type: 'move', id: h.id, ox: p.x - s.x, oy: p.y - s.y, snap: snapshot(), moved: false };
    }
    return;
  }
  if (h?.kind === 'transition') {
    select(h);
    drag = { type: 'bend', id: h.id, snap: snapshot(), moved: false, sx: e.clientX, sy: e.clientY };
    return;
  }

  if (mode === 'state' || mode === 'initial' || mode === 'final') {
    addNode(mode, p);
    setMode('select');
    setTimeout(focusPrimaryField, 0);   // nach dem mousedown, sonst geht der Fokus verloren
    return;
  }
  select(null);
  startPan();
});

svg.addEventListener('pointermove', e => {
  if (!drag) return;
  if (drag.type === 'pan') {
    view.x = drag.vx + e.clientX - drag.sx;
    view.y = drag.vy + e.clientY - drag.sy;
    applyView();
  } else if (drag.type === 'move') {
    const p = toWorld(e), s = byId(drag.id);
    const nx = e.altKey ? p.x - drag.ox : snapToGrid(p.x - drag.ox);
    const ny = e.altKey ? p.y - drag.oy : snapToGrid(p.y - drag.oy);
    if (nx !== s.x || ny !== s.y) { s.x = nx; s.y = ny; drag.moved = true; render(); }
  } else if (drag.type === 'link') {
    drag.cur = toWorld(e);
    render();
  } else if (drag.type === 'bend') {
    if (!drag.moved && Math.hypot(e.clientX - drag.sx, e.clientY - drag.sy) < 4) return;
    drag.moved = true;
    bendTransition(model.transitions.find(t => t.id === drag.id), toWorld(e));
    render();
  }
});

/** Pfeil so biegen, dass er durch Punkt p läuft (Schleifen: in Richtung p drehen) */
function bendTransition(t, p) {
  if (!t) return;
  const a = byId(t.from), b = byId(t.to);
  if (!a || !b) return;
  if (a === b) {
    let ang = Math.atan2(p.y - a.y, p.x - a.x);
    const step = Math.PI / 12;                       // auf 15°-Schritte einrasten
    ang = Math.round(ang / step) * step;
    t.angle = ang;
    return;
  }
  const dx = b.x - a.x, dy = b.y - a.y, len = Math.hypot(dx, dy) || 1;
  const nx = -dy / len, ny = dx / len;
  const curv = (p.x - (a.x + b.x) / 2) * nx + (p.y - (a.y + b.y) / 2) * ny;
  t.bend = Math.abs(curv) < 8 ? 0 : Math.round(curv);   // nahe der Geraden einrasten
}

function resetBend(t) {
  if (t.bend == null && t.angle == null) return;
  pushUndo();
  delete t.bend;
  delete t.angle;
  changed();
}

svg.addEventListener('pointerup', e => {
  if (!drag) return;
  const d = drag;
  drag = null;
  svg.classList.remove('panning');
  if (d.type === 'move' && d.moved) { pushUndo(d.snap); persist(); }
  if (d.type === 'pan') persist();
  if (d.type === 'bend' && d.moved) { pushUndo(d.snap); persist(); renderPanel(); }
  if (d.type === 'link') {
    render();
    const h = hitAt(e.clientX, e.clientY);
    if (h?.kind === 'state') addTransition(d.from, h.id);
  }
});

svg.addEventListener('dblclick', e => {
  const h = hitAt(e.clientX, e.clientY);
  if (!h) {
    addNode('state', toWorld(e));
  } else {
    select(h);
  }
  focusPrimaryField();
});

svg.addEventListener('wheel', e => {
  e.preventDefault();
  const r = svg.getBoundingClientRect();
  const mx = e.clientX - r.left, my = e.clientY - r.top;
  const k = Math.min(4, Math.max(0.2, view.k * Math.exp(-e.deltaY * 0.0015)));
  view.x = mx - (mx - view.x) * (k / view.k);
  view.y = my - (my - view.y) * (k / view.k);
  view.k = k;
  applyView();
  persist();
}, { passive: false });

document.addEventListener('keydown', e => {
  const inField = e.target.matches('input, textarea, select');
  const ctrl = e.ctrlKey || e.metaKey;
  const key = e.key.toLowerCase();

  if (ctrl && key === 's') { e.preventDefault(); saveJson(); return; }
  if (inField) {
    if (e.key === 'Escape' || (e.key === 'Enter' && e.target.tagName === 'INPUT')) e.target.blur();
    return;
  }
  if (ctrl && key === 'z') { e.preventDefault(); e.shiftKey ? redo() : undo(); return; }
  if (ctrl && key === 'y') { e.preventDefault(); redo(); return; }
  if (ctrl) return;

  if (e.key === 'Delete' || e.key === 'Backspace') { e.preventDefault(); deleteSelected(); return; }
  if (e.key === 'Escape') { setMode('select'); select(null); return; }
  if (isAuto()) {
    if (e.key === 'ArrowRight') { e.preventDefault(); simStep(); return; }
    if (e.key === 'ArrowLeft') { e.preventDefault(); simBack(); return; }
    if (key === 's') { toggleFlag('start'); return; }
    if (key === 'e') { toggleFlag('accepting'); return; }
  }
  const modes = { v: 'select', z: 'state', s: 'initial', e: 'final', t: 'transition' };
  if (modes[key]) setMode(modes[key]);
  if (key === 'f') fit();
});

/* ---------------- Datei: Speichern / Öffnen / Export ---------------- */

function fileBaseName() {
  return (model.name || 'zustandsdiagramm').replace(/[\\/:*?"<>|]+/g, '_').trim() || 'zustandsdiagramm';
}

function download(blob, filename) {
  const a = document.createElement('a');
  a.href = URL.createObjectURL(blob);
  a.download = filename;
  document.body.appendChild(a);
  a.click();
  a.remove();
  setTimeout(() => URL.revokeObjectURL(a.href), 1000);
}

function saveJson() {
  download(new Blob([JSON.stringify(model, null, 2)], { type: 'application/json' }), fileBaseName() + '.json');
  status('Gespeichert als ' + fileBaseName() + '.json');
}

function openJson(file) {
  const reader = new FileReader();
  reader.onload = () => {
    try {
      const m = JSON.parse(reader.result);
      if (!Array.isArray(m.states) || !Array.isArray(m.transitions)) throw new Error('Ungültiges Format');
      pushUndo();
      model = normalizeModel({ ...m, name: m.name || file.name.replace(/\.json$/i, '') });
      selected = null;
      nameInput.value = model.name;
      changed();
      fit();
      status('Geöffnet: ' + file.name);
    } catch (err) {
      alert('Die Datei konnte nicht geöffnet werden:\n' + err.message);
    }
  };
  reader.readAsText(file);
}

function buildExportSvg() {
  if (!model.states.length) { alert('Das Diagramm ist leer.'); return null; }
  const prev = selected;
  selected = null;
  exporting = true;
  render();
  const bb = world.getBBox();
  const pad = 30;
  const w = Math.ceil(bb.width + 2 * pad), h = Math.ceil(bb.height + 2 * pad);

  const root = document.createElementNS(NS, 'svg');
  root.setAttribute('xmlns', NS);
  root.setAttribute('width', w);
  root.setAttribute('height', h);
  root.setAttribute('viewBox', `${bb.x - pad} ${bb.y - pad} ${w} ${h}`);
  el('rect', { x: bb.x - pad, y: bb.y - pad, width: w, height: h, fill: '#ffffff' }, root);
  const defs = svg.querySelector('defs').cloneNode(true);
  defs.querySelector('#grid')?.remove();
  root.appendChild(defs);
  const g = world.cloneNode(true);
  g.removeAttribute('transform');
  g.removeAttribute('id');
  root.appendChild(g);

  selected = prev;
  exporting = false;
  render();
  return { text: new XMLSerializer().serializeToString(root), w, h };
}

function exportSvg() {
  const r = buildExportSvg();
  if (r) download(new Blob([r.text], { type: 'image/svg+xml' }), fileBaseName() + '.svg');
}

function exportPng() {
  const r = buildExportSvg();
  if (!r) return;
  const img = new Image();
  img.onload = () => {
    const scale = 2;
    const canvas = document.createElement('canvas');
    canvas.width = r.w * scale;
    canvas.height = r.h * scale;
    const ctx = canvas.getContext('2d');
    ctx.scale(scale, scale);
    ctx.drawImage(img, 0, 0, r.w, r.h);
    canvas.toBlob(b => download(b, fileBaseName() + '.png'), 'image/png');
  };
  img.src = 'data:image/svg+xml;charset=utf-8,' + encodeURIComponent(r.text);
}

/* ---------------- Toolbar ---------------- */

for (const [k, v] of Object.entries(KINDS)) {
  const o = document.createElement('option');
  o.value = k; o.textContent = v.label;
  kindSelect.appendChild(o);
}
kindSelect.addEventListener('change', () => { setKind(kindSelect.value); kindSelect.blur(); });

document.querySelectorAll('#tools button').forEach(b =>
  b.addEventListener('click', () => setMode(b.dataset.mode)));

document.getElementById('btnNew').addEventListener('click', () => {
  if (model.states.length && !confirm('Aktuelles Diagramm verwerfen und neu beginnen?\n(Rückgängig ist möglich.)')) return;
  pushUndo();
  model = emptyModel(model.kind);
  selected = null;
  nameInput.value = model.name;
  changed();
  fit();
});
document.getElementById('btnOpen').addEventListener('click', () => document.getElementById('fileInput').click());
document.getElementById('fileInput').addEventListener('change', e => {
  const f = e.target.files[0];
  if (f) openJson(f);
  e.target.value = '';
});
document.getElementById('btnSave').addEventListener('click', saveJson);
document.getElementById('btnSvg').addEventListener('click', exportSvg);
document.getElementById('btnPng').addEventListener('click', exportPng);
document.getElementById('btnUndo').addEventListener('click', undo);
document.getElementById('btnRedo').addEventListener('click', redo);
document.getElementById('btnFit').addEventListener('click', fit);

nameInput.addEventListener('focus', () => { pendingSnap = snapshot(); });
nameInput.addEventListener('input', () => { model.name = nameInput.value; persist(); });
nameInput.addEventListener('change', () => { if (pendingSnap !== snapshot()) pushUndo(pendingSnap); });

document.getElementById('simReset').addEventListener('click', simReset);
document.getElementById('simBack').addEventListener('click', simBack);
document.getElementById('simStep').addEventListener('click', simStep);
document.getElementById('simRun').addEventListener('click', simRunAll);
simWord.addEventListener('input', () => { invalidateSim(); render(); persist(); });
simWord.addEventListener('keydown', e => { if (e.key === 'Enter') { e.preventDefault(); simRunAll(); } });

/* ---------------- Start ---------------- */

function exampleModel() {
  const s = (id, type, name, x, y, activities = '') => ({ id, type, name, x, y, activities });
  const t = (id, from, to, label) => ({ id, from, to, label });
  return normalizeModel({
    name: 'Beispiel Tür',
    states: [
      s('s0', 'initial', '', 120, 200),
      s('s1', 'state', 'Geschlossen', 320, 200),
      s('s2', 'state', 'Offen', 620, 200, 'entry / Licht an\nexit / Licht aus'),
      s('s3', 'state', 'Verriegelt', 320, 400),
      s('s4', 'final', '', 620, 400),
    ],
    transitions: [
      t('t0', 's0', 's1', ''),
      t('t1', 's1', 's2', 'öffnen'),
      t('t2', 's2', 's1', 'schließen'),
      t('t3', 's1', 's3', 'abschließen [Schlüssel passt]'),
      t('t4', 's3', 's1', 'aufschließen'),
      t('t5', 's3', 's4', 'ausbauen'),
      t('t6', 's2', 's2', 'klingeln / Gong'),
    ],
  });
}

(function init() {
  let saved = null;
  try { saved = JSON.parse(localStorage.getItem(STORAGE_KEY)); } catch { /* egal */ }
  if (saved?.model?.states) {
    model = normalizeModel(saved.model);
    if (saved.view) view = saved.view;
    simWord.value = saved.word || '';
  } else {
    model = exampleModel();
  }
  nameInput.value = model.name;
  setMode('select');
  updateKindUi();
  render();
  renderPanel();
  updateButtons();
  if (!saved?.view) fit();
})();
