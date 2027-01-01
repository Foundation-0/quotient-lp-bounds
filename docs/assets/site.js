/* Quotient LP bounds: showcase behaviour. Plain JavaScript, no dependencies. */
(() => {
  "use strict";
  const $ = (s, r = document) => r.querySelector(s);
  const $$ = (s, r = document) => [...r.querySelectorAll(s)];
  const NS = "http://www.w3.org/2000/svg";
  const el = (tag, attrs = {}, parent) => {
    const n = document.createElementNS(NS, tag);
    for (const k in attrs) n.setAttribute(k, attrs[k]);
    if (parent) parent.appendChild(n);
    return n;
  };
  const calm = matchMedia("(prefers-reduced-motion: reduce)").matches;
  const ones = (x) => { let c = 0; while (x) { c += x & 1; x >>= 1; } return c; };
  const ease = (t) => (t < 0.5 ? 4 * t * t * t : 1 - Math.pow(-2 * t + 2, 3) / 2);
  const ramp = ["#7fbacb", "#57a3b7", "#26839b", "#0a6179", "#08404f"];

  /* ---------- Menu ---------- */
  const menu = $(".menu"), nav = $(".nav");
  const setMenu = (open) => { nav.classList.toggle("open", open); menu.setAttribute("aria-expanded", String(open)); };
  menu.addEventListener("click", () => setMenu(!nav.classList.contains("open")));
  nav.addEventListener("click", (e) => { if (e.target.closest("a")) setMenu(false); });
  document.addEventListener("keydown", (e) => {
    if (e.key === "Escape" && nav.classList.contains("open")) { setMenu(false); menu.focus(); }
  });

  /* ---------- Hero: the 6-cube folds into 7 distance classes ---------- */
  {
    const svg = $("#fold-svg"), range = $("#fold-range"), out = $("#fold-out");
    svg.textContent = "";
    const W = 760, H = 440, n = 6, N = 64;
    const classes = Array.from({ length: n + 1 }, () => []);
    for (let i = 0; i < N; i++) classes[ones(i)].push(i);
    const colX = (k) => 40 + (k * (W - 80)) / n;
    const pos = new Array(N);
    classes.forEach((c, k) => c.forEach((v, j) => {
      const gap = Math.min(21, 420 / c.length);
      pos[v] = [colX(k), H / 2 + (j - (c.length - 1) / 2) * gap];
    }));
    const gE = el("g", {}, svg), gV = el("g", {}, svg), gT = el("g", {}, svg);
    const edges = [];
    for (let i = 0; i < N; i++) for (let b = 0; b < n; b++) {
      const j = i | (1 << b);
      if (j !== i) edges.push([i, j, el("line", { class: "e", "stroke-width": 1 }, gE)]);
    }
    const tint = ["#f39a6b", "#cfe6ee", "#b9dae5", "#9fcbd9", "#b9dae5", "#cfe6ee", "#f39a6b"];
    const dots = pos.map((p, i) => el("circle", { fill: tint[ones(i)] }, gV));
    const labels = classes.map((c, k) => {
      const t = el("text", { x: colX(k), y: H / 2 + 8 }, gT);
      t.textContent = c.length;
      return t;
    });
    const draw = (pct) => {
      const t = ease(pct / 100);
      const ys = pos.map((p) => p[1] + (H / 2 - p[1]) * t);
      dots.forEach((d, i) => {
        const size = classes[ones(i)].length;
        d.setAttribute("cx", pos[i][0]);
        d.setAttribute("cy", ys[i]);
        d.setAttribute("r", 5.5 + (11 + 5.4 * Math.sqrt(size) - 5.5) * t);
      });
      edges.forEach(([a, b, l]) => {
        l.setAttribute("x1", pos[a][0]); l.setAttribute("y1", ys[a]);
        l.setAttribute("x2", pos[b][0]); l.setAttribute("y2", ys[b]);
        l.setAttribute("stroke-opacity", 0.26 + 0.5 * t);
      });
      labels.forEach((l) => l.setAttribute("opacity", Math.max(0, (t - 0.9) * 10)));
      const text = pct >= 100 ? "7 classes" : pct <= 0 ? "64 states" : Math.round(pct) + "%";
      out.textContent = text;
      range.setAttribute("aria-valuetext", pct >= 100 ? "Folded: 7 classes" : pct <= 0 ? "Unfolded: 64 states" : Math.round(pct) + " percent folded");
    };
    let raf = 0;
    range.addEventListener("input", () => { cancelAnimationFrame(raf); raf = -1; draw(+range.value); });
    draw(+range.value);
    if (!calm) {
      /* fold, pause, reopen; any use of the slider takes over */
      const wait = 900, fold = 2200, hold = 1400, open = 1800, t0 = performance.now();
      const tick = (now) => {
        if (raf === -1) return;
        const t = now - t0 - wait, done = t > fold + hold + open;
        const p = done ? 0 : Math.max(0, Math.min(1, t / fold, 1 - (t - fold - hold) / open));
        range.value = p * 100; draw(p * 100);
        if (!done) raf = requestAnimationFrame(tick);
      };
      raf = requestAnimationFrame(tick);
    }
  }

  /* ---------- The 4-cube drawn as rows by number of ones ---------- */
  const words = Array.from({ length: 16 }, (_, i) => i);
  const name = (i) => i.toString(2).padStart(4, "0");
  const rowY = (w) => 395 - w * 90;
  const slot = (() => {
    const rows = [[], [], [], [], []];
    [...words].sort((a, b) => b - a).forEach((i) => rows[ones(i)].push(i));
    const p = {};
    rows.forEach((r, w) => r.forEach((v, j) => { p[v] = [200 + (j - (r.length - 1) / 2) * 66, rowY(w)]; }));
    return p;
  })();
  const cubeEdges = [];
  words.forEach((i) => { for (let b = 0; b < 4; b++) if (!(i & (1 << b))) cubeEdges.push([i, i | (1 << b)]); });

  {
    const svg = $("#cube-svg"), desc = $("#cube-desc");
    const gE = el("g", {}, svg), gX = el("g", {}, svg), gV = el("g", {}, svg);
    const defs = el("defs", {}, svg);
    const mk = el("marker", { id: "arrow", viewBox: "0 0 10 10", refX: 7, refY: 5, markerWidth: 4.5, markerHeight: 4.5, orient: "auto" }, defs);
    el("path", { d: "M0 0L10 5L0 10z", fill: "#c2410c", style: "stroke:none" }, mk);
    const lines = cubeEdges.map(() => el("line", {}, gE));
    const pills = words.map((i) => {
      const w = ones(i), g = el("g", { class: "pill" + (w < 2 ? " dark" : "") }, gV);
      el("rect", { x: -28, y: -15, width: 56, height: 30, rx: 15, fill: ramp[w] }, g);
      el("text", {}, g).textContent = name(i);
      return g;
    });
    const classWords = ["1 word", "4 words", "6 words", "4 words", "1 word"];
    const cls = classWords.map((t, w) => {
      const g = el("g", { class: "pill" + (w < 2 ? " dark" : ""), transform: `translate(200 ${rowY(w)})` }, gX);
      el("rect", { x: -46, y: -18, width: 92, height: 36, rx: 18, fill: ramp[w] }, g);
      el("text", { style: "letter-spacing:0" }, g).textContent = t;
      return g;
    });
    const rowLab = classWords.map((_, w) => {
      const t = el("text", { class: "lab", x: 262, y: rowY(w) + 4 }, gX);
      t.textContent = w === 1 ? "one 1" : ["no 1s", "", "two 1s", "three 1s", "four 1s"][w];
      return t;
    });
    const hs = classWords.map((_, w) => { const t = el("text", { class: "h", x: 138, y: rowY(w) + 6 }, gX); t.textContent = "h = " + w; return t; });
    const flows = [4, 3, 2, 1].map((w) => {
      const g = el("g", {}, gX);
      el("path", { class: "flow", d: `M200 ${rowY(w) + 20}L200 ${rowY(w - 1) - 23}`, "marker-end": "url(#arrow)" }, g);
      const t = el("text", { class: "y", x: 212, y: (rowY(w) + rowY(w - 1)) / 2 + 5 }, g);
      t.textContent = "flow 1, cost 1";
      return g;
    });

    let at = words.map((i) => slot[i].slice()), merged = 0, raf = 0;
    const paint = () => {
      pills.forEach((g, i) => { g.setAttribute("transform", `translate(${at[i][0]} ${at[i][1]})`); g.setAttribute("opacity", 1 - merged); });
      lines.forEach((l, k) => {
        const [a, b] = cubeEdges[k];
        l.setAttribute("x1", at[a][0]); l.setAttribute("y1", at[a][1]);
        l.setAttribute("x2", at[b][0]); l.setAttribute("y2", at[b][1]);
      });
      gX.setAttribute("opacity", merged);
    };
    const go = (target, m) => {
      cancelAnimationFrame(raf);
      const from = at.map((p) => p.slice()), m0 = merged, t0 = performance.now(), dur = calm ? 1 : 750;
      const tick = (now) => {
        const p = Math.min(1, (now - t0) / dur), e = ease(p);
        at = from.map((f, i) => [f[0] + (target[i][0] - f[0]) * e, f[1] + (target[i][1] - f[1]) * e]);
        merged = m0 + (m - m0) * (m > m0 ? Math.max(0, (p - 0.7) / 0.3) : Math.min(1, p / 0.3));
        paint();
        if (p < 1) raf = requestAnimationFrame(tick);
      };
      raf = requestAnimationFrame(tick);
    };
    const flat = words.map((i) => slot[i]);
    const folded = words.map((i) => [200, rowY(ones(i))]);
    const tabs = $$(".steps button"), panels = $$(".panel");
    const say = [
      "Sixteen four-bit words in five rows, 0000 at the bottom and 1111 at the top. A line joins two words that differ in one bit.",
      "The same sixteen words. Reordering the four bit positions moves words sideways within their row and keeps every line.",
      "Each row has folded into one class. From bottom to top the classes hold 1, 4, 6, 4 and 1 words, joined in a single chain.",
      "The chain of five classes with heights 0, 1, 2, 3, 4 from bottom to top, and one unit of flow running down its four links, each of cost 1."
    ];
    let perm = words.slice();
    const select = (k, focus) => {
      tabs.forEach((t, i) => { t.setAttribute("aria-selected", String(i === k)); t.tabIndex = i === k ? 0 : -1; panels[i].hidden = i !== k; });
      if (focus) tabs[k].focus();
      perm = words.slice();
      $("#perm-note").textContent = "";
      desc.textContent = say[k];
      const cert = k === 3;
      hs.concat(flows).forEach((n) => { n.style.display = cert ? "" : "none"; });
      rowLab.forEach((n) => { n.style.display = cert ? "none" : ""; });
      gE.style.display = cert ? "none" : "";
      go(k < 2 ? flat : folded, k < 2 ? 0 : 1);
    };
    tabs.forEach((t, k) => {
      t.addEventListener("click", () => select(k));
      t.addEventListener("keydown", (e) => {
        const to = { ArrowRight: k + 1, ArrowLeft: k - 1, Home: 0, End: 3 }[e.key];
        if (to === undefined) return;
        e.preventDefault(); select((to + 4) % 4, true);
      });
    });
    $$("[data-next]").forEach((b) => b.addEventListener("click", () => select(+b.dataset.next, true)));
    const apply = (f, text) => {
      perm = perm.map(f);
      go(perm.map((v) => slot[v]), 0);
      const home = perm.every((v, i) => v === i);
      $("#perm-note").textContent = text + (home ? " Every word is back where it started." : " Every word stayed in its row, and every line still joins words one bit apart.");
    };
    /* bits are numbered 1 to 4 from the left */
    $("#swap").addEventListener("click", () => apply((v) => (v & 3) | ((v & 8) >> 1) | ((v & 4) << 1), "Swapped bits 1 and 2."));
    $("#turn").addEventListener("click", () => apply((v) => ((v << 1) & 15) | (v >> 3), "Moved bit 1 to the end."));
    paint(); select(0);
  }

  /* ---------- Code builder ---------- */
  {
    const board = $("#board"), svg = $("svg", board), F = [8, 3, 0, -1, 0];
    const lines = cubeEdges.map(([a, b]) => el("line", { x1: slot[a][0], y1: slot[a][1], x2: slot[b][0], y2: slot[b][1] }, svg));
    const set = new Set();
    const order = [...words].sort((a, b) => ones(b) - ones(a) || b - a);
    const btns = {};
    order.forEach((i) => {
      const b = document.createElement("button");
      b.type = "button"; b.className = "word"; b.textContent = name(i);
      b.setAttribute("aria-pressed", "false");
      b.style.left = (slot[i][0] / 400) * 100 + "%";
      b.style.top = (slot[i][1] / 430) * 100 + "%";
      b.addEventListener("click", () => { set.has(i) ? set.delete(i) : set.add(i); draw(); });
      board.appendChild(b); btns[i] = b;
    });
    const meter = $("#meter");
    for (let i = 0; i < 16; i++) meter.appendChild(document.createElement("span"));
    const fmt = (x) => (Number.isInteger(x) ? String(x) : x.toFixed(2)).replace("-", "\u2212");
    const draw = () => {
      const c = [...set], n = c.length, A = [0, 0, 0, 0, 0], clash = new Set();
      c.forEach((x) => c.forEach((y) => { const d = ones(x ^ y); A[d]++; if (d === 1) { clash.add(x); clash.add(y); } }));
      const pairs = A[1] / 2;
      words.forEach((i) => { btns[i].setAttribute("aria-pressed", String(set.has(i))); btns[i].classList.toggle("clash", clash.has(i)); });
      lines.forEach((l, k) => l.classList.toggle("bad", set.has(cubeEdges[k][0]) && set.has(cubeEdges[k][1])));
      $("#size").textContent = n;
      $$("span", meter).forEach((s, i) => { s.className = i < n ? (i >= 8 ? "over" : "on") : ""; });
      let total = 0;
      for (let d = 0; d < 5; d++) {
        const a = n ? A[d] / n : 0, v = a * F[d];
        total += v;
        $("#a" + d).textContent = n ? fmt(a) : "0";
        $("#pr" + d).textContent = n ? fmt(v) : "0";
      }
      $("#ptotal").textContent = fmt(total);
      $("#verdict").textContent =
        n === 0 ? "Pick words in the picture. Two words joined by a line are too close." :
        pairs ? `${pairs} ${pairs === 1 ? "pair is" : "pairs are"} only one bit apart, so this choice breaks the rule${n > 8 ? ". Any choice of nine or more must." : "."}` :
        n === 8 ? "Eight words, no clash. This meets the ceiling, so 8 is the exact answer." :
        `Valid so far. The check reads ${n} \u2264 ${fmt(total)} \u2264 8.`;
    };
    $("#even").addEventListener("click", () => { set.clear(); words.filter((i) => ones(i) % 2 === 0).forEach((i) => set.add(i)); draw(); });
    $("#clear").addEventListener("click", () => { set.clear(); draw(); });
    draw();
  }

  /* ---------- Chart tooltip ---------- */
  const tip = $("#tip");
  const showTip = (node, title, body) => {
    tip.textContent = "";
    const s = document.createElement("strong"); s.textContent = title;
    tip.append(s, body); tip.hidden = false;
    const r = node.getBoundingClientRect(), t = tip.getBoundingClientRect();
    const x = Math.max(8, Math.min(innerWidth - t.width - 8, r.left + r.width / 2 - t.width / 2));
    const above = r.top - t.height - 8;
    tip.style.left = x + "px";
    tip.style.top = (above > 64 ? above : Math.min(innerHeight - t.height - 8, r.bottom + 8)) + "px";
  };
  const hideTip = () => { tip.hidden = true; };
  addEventListener("scroll", hideTip, { passive: true });
  document.addEventListener("keydown", (e) => { if (e.key === "Escape") hideTip(); });
  const hit = (svg, x, y, w, h, title, body) => {
    const r = el("rect", { class: "hit", x, y, width: w, height: h, tabindex: 0, role: "img", "aria-label": title + ". " + body }, svg);
    r.addEventListener("pointerenter", () => showTip(r, title, body));
    r.addEventListener("pointerleave", hideTip);
    r.addEventListener("focus", () => showTip(r, title, body));
    r.addEventListener("blur", hideTip);
  };
  const text = (svg, x, y, s, a = {}) => { el("text", { x, y, ...a }, svg).textContent = s; };

  /* Both charts read their numbers from the tables beside them and redraw for narrow screens. */
  const charts = [];
  {
    const host = $("#pack-chart"), rows = $$("#pack-table tbody tr").map((r) => r.dataset);
    charts.push(() => {
      const W = Math.max(300, host.clientWidth), H = 330, L = 44, R = 8, T = 20, B = 44;
      host.textContent = "";
      const svg = el("svg", { viewBox: `0 0 ${W} ${H}`, role: "group", "aria-label": "Ratio of certified density bound to record density, by dimension. Full values are in the table below." }, host);
      const y = (v) => T + (H - T - B) * (1 - Math.log(v) / Math.log(32)), step = (W - L - R) / rows.length;
      [1, 2, 4, 8, 16, 32].forEach((v) => {
        el("line", { class: v === 1 ? "axis" : "grid", x1: L, x2: W - R, y1: y(v), y2: y(v) }, svg);
        text(svg, L - 8, y(v) + 4, v + "\u00d7", { "text-anchor": "end" });
      });
      rows.forEach((r, i) => {
        const x = L + step * (i + 0.5), v = 1 + +r.e, met = r.met === "1";
        if (!met) el("line", { class: "gap", x1: x, x2: x, y1: y(1), y2: y(v), "stroke-width": 2 }, svg);
        el("circle", { class: (met ? "met" : "gap") + " ring", cx: x, cy: y(v), r: 6 }, svg);
        if (W > 520 || ["2", "4", "8", "12", "24", "36"].includes(r.d)) text(svg, x, H - B + 24, r.d, { "text-anchor": "middle" });
        if (r.d === "36") text(svg, x + 6, y(v) - 12, "29\u00d7", { class: "dir", "text-anchor": "end" });
        hit(svg, x - step / 2, T, step, H - T - B, "Dimension " + r.d, met ? `Bound and record (${r.rec}) agree to within ${r.show}.` : `The bound is ${v.toFixed(v < 2 ? 3 : 1)} times the density of the record packing (${r.rec}).`);
      });
      text(svg, W - R, H - 4, "dimension", { "text-anchor": "end" });
    });
  }
  {
    const host = $("#cap-chart"), rows = $$("#cap-table tbody tr").map((r) => r.dataset);
    charts.push(() => {
      const W = Math.max(300, host.clientWidth), rh = 40, T = 10, B = 44, H = T + B + rh * rows.length, L = W < 480 ? 74 : 92, R = 26, min = 15, max = 130;
      host.textContent = "";
      const svg = el("svg", { viewBox: `0 0 ${W} ${H}`, role: "group", "aria-label": "Certified interval for the largest spherical code in seven cases. Full values are in the table below." }, host);
      const x = (v) => L + ((W - L - R) * (v - min)) / (max - min);
      [25, 50, 75, 100, 125].forEach((v) => {
        el("line", { class: "grid", x1: x(v), x2: x(v), y1: T, y2: H - B }, svg);
        text(svg, x(v), H - B + 22, v, { "text-anchor": "middle" });
      });
      rows.forEach((r, i) => {
        const y = T + rh * (i + 0.5), lo = +r.lo, hi = +r.hi, lp = +r.lp;
        text(svg, 0, y + 4, `d=${r.d}, s=${r.s}`, { class: "dir" });
        el("line", { class: "gap", x1: x(lo), x2: x(hi), y1: y, y2: y, "stroke-width": 2, "stroke-opacity": 0.45 }, svg);
        el("line", { class: "lp", x1: x(lp), x2: x(lp), y1: y - 9, y2: y + 9 }, svg);
        el("circle", { class: "met ring", cx: x(lo), cy: y, r: W < 480 ? 5 : 6 }, svg);
        el("circle", { class: "gap ring", cx: x(hi), cy: y, r: W < 480 ? 5 : 6 }, svg);
        hit(svg, L, y - rh / 2, W - L - R, rh, `Dimension ${r.d}, cosine at most ${r.s}`, `A code with ${lo} points is known. The certificate proves no code has more than ${hi}. The earlier linear bound was ${r.lp}.`);
      });
      text(svg, W - R, H - 4, "number of points", { "text-anchor": "end" });
    });
  }
  const drawCharts = () => { hideTip(); charts.forEach((f) => f()); };
  drawCharts();
  let lastW = innerWidth, timer;
  addEventListener("resize", () => { if (innerWidth === lastW) return; lastW = innerWidth; clearTimeout(timer); timer = setTimeout(drawCharts, 120); });

  /* ---------- Filters ---------- */
  const seg = (root, fn) => root.addEventListener("click", (e) => {
    const b = e.target.closest("button"); if (!b) return;
    $$("button", root).forEach((x) => x.setAttribute("aria-pressed", String(x === b)));
    fn(b.dataset.v);
  });
  {
    const rows = $$("#cand tbody tr"), st = $("#cand-status");
    const run = (v) => {
      let n = 0;
      rows.forEach((r) => { r.hidden = v !== "all" && r.dataset.k !== v; if (!r.hidden) n++; });
      st.textContent = `Showing ${n} of ${rows.length} rows.`;
    };
    seg($("#cand-seg"), run); run("all");
  }
  {
    const items = $$("#index > li"), st = $("#index-status"), q = $("#q");
    let area = "all";
    const run = () => {
      const s = q.value.trim().toLowerCase(); let n = 0;
      items.forEach((r) => {
        const ok = (area === "all" || r.dataset.a === area) && (!s || r.textContent.toLowerCase().includes(s));
        r.hidden = !ok; if (ok) n++;
      });
      st.textContent = n ? `Showing ${n} of ${items.length} studies.` : `No study matches. Clear the search or choose All.`;
    };
    seg($("#index-seg"), (v) => { area = v; run(); });
    q.addEventListener("input", run); run();
  }

  /* ---------- Certificate check, in exact rational arithmetic ---------- */
  {
    const gcd = (a, b) => { a = a < 0n ? -a : a; while (b) [a, b] = [b, a % b]; return a; };
    const mk = (n, d = 1n) => { const g = gcd(n, d) || 1n; return [n / g, d / g]; };
    const Q = (v) => {
      if (typeof v === "number") { if (!Number.isSafeInteger(v)) throw new Error("not an exact integer"); return mk(BigInt(v)); }
      const m = /^(-?\d+)(?:\/([1-9]\d*))?$/.exec(v); if (!m) throw new Error("not an exact rational");
      return mk(BigInt(m[1]), BigInt(m[2] || 1));
    };
    const add = (a, b) => mk(a[0] * b[1] + b[0] * a[1], a[1] * b[1]);
    const sub = (a, b) => mk(a[0] * b[1] - b[0] * a[1], a[1] * b[1]);
    const mul = (a, b) => mk(a[0] * b[0], a[1] * b[1]);
    const gt = (a, b) => a[0] * b[1] > b[0] * a[1];
    const eq = (a, b) => a[0] === b[0] && a[1] === b[1];
    const str = (a) => (a[1] === 1n ? String(a[0]) : a[0] + "/" + a[1]);
    const zero = mk(0n);

    const check = (c, bump) => {
      const n = c.num_vertices, goals = new Set(c.goals), mu = c.weights_mu.map(Q), h = c.primal_h.map(Q), y = c.dual_edge_y.map(Q);
      const E = c.edges.map(([u, v, w]) => [u, v, Q(w)]);
      const cap = c.upper_caps && c.upper_caps.map(Q), z = c.upper_caps ? c.dual_cap_z.map(Q) : mu.map(() => zero);
      let bumped = -1;
      if (bump) {
        const t = E.find(([u, v, w]) => !goals.has(u) && u !== v && eq(sub(h[u], h[v]), w));
        bumped = t[0]; h[bumped] = add(h[bumped], [1n, 1000000n]);
      }
      const out = [], put = (label, bad, good) => out.push({ label, ok: bad === null, detail: bad === null ? good : bad });
      const all = [...Array(n).keys()];
      const g = all.find((u) => gt(zero, h[u]) || (goals.has(u) && !eq(h[u], zero)) || (cap && gt(h[u], cap[u])));
      put("Goal heights are 0, no height is negative" + (cap ? ", caps hold" : ""), g === undefined ? null : `fails at state ${g}`, `${n} states`);
      const e = E.findIndex(([u, v, w]) => gt(sub(h[u], h[v]), w));
      put("No edge drops by more than its cost", e < 0 ? null : `fails on edge ${E[e][0]} \u2192 ${E[e][1]}`, `${E.length} edges`);
      const neg = y.concat(z).some((v) => gt(zero, v));
      put("Every multiplier is non-negative", neg ? "a multiplier is negative" : null, `${y.length + (cap ? n : 0)} multipliers`);
      const net = z.slice(); E.forEach(([u, v], k) => { net[u] = add(net[u], y[k]); net[v] = sub(net[v], y[k]); });
      const f = all.find((u) => !goals.has(u) && gt(mu[u], net[u]));
      put("Flow covers the weight of every non-goal state", f === undefined ? null : `fails at state ${f}`, `${n - goals.size} states`);
      const P = all.reduce((s, u) => add(s, mul(mu[u], h[u])), zero);
      let D = E.reduce((s, x, k) => add(s, mul(x[2], y[k])), zero);
      if (cap) D = all.reduce((s, u) => add(s, mul(cap[u], z[u])), D);
      const same = eq(P, D) && eq(P, Q(c.primal_objective)) && eq(D, Q(c.dual_objective));
      put("The two totals are equal", same ? null : `${str(P)} and ${str(D)}`, `${str(P)} = ${str(D)}`);
      return { out, ok: out.every((r) => r.ok), P, D, bumped };
    };

    const blank = $("#checks").innerHTML;
    const list = $("#checks"), sum = $("#check-sum"), runB = $("#run"), bumpB = $("#bump");
    let which = 0, data = null;
    const load = async () => {
      if (data) return data;
      const r = await fetch("assets/data/certificate.json");
      if (!r.ok) throw new Error("HTTP " + r.status);
      return (data = JSON.parse(await r.text()));
    };
    const run = async (bump) => {
      try {
        const c = (await load()).instances[which], res = check(c, bump);
        list.textContent = "";
        res.out.forEach((r) => {
          const li = document.createElement("li"); li.className = r.ok ? "ok" : "no";
          const s = document.createElement("span"), l = document.createElement("span"), d = document.createElement("span");
          s.className = "s"; s.textContent = r.ok ? "\u2713" : "\u2717"; s.setAttribute("role", "img"); s.setAttribute("aria-label", r.ok ? "Passed" : "Failed");
          l.textContent = r.label; d.className = "d"; d.textContent = r.detail;
          li.append(s, l, d); list.appendChild(li);
        });
        sum.textContent = res.ok
          ? `Accepted. The best possible total is exactly ${str(res.P)}.`
          : `Rejected, as it should be. Raising the height of state ${res.bumped} by one millionth breaks the proof.`;
      } catch (err) {
        list.innerHTML = blank;
        sum.textContent = location.protocol === "file:" ? "The certificate file cannot be loaded from a local folder. Open this page through a web server, or run the command below." : "The certificate file did not load. Try again, or run the command below.";
      }
    };
    seg($("#inst"), (v) => { which = +v; list.innerHTML = blank; sum.textContent = "Ready to check."; });
    runB.addEventListener("click", () => run(false));
    bumpB.addEventListener("click", () => run(true));
  }
})();
