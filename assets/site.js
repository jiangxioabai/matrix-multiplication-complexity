const byId = id => document.getElementById(id);
const integer = new Intl.NumberFormat("en");
const text = (id, value) => { byId(id).textContent = value; };

function listen(ids, callback) {
  for (const id of ids) byId(id).addEventListener("input", callback);
  callback();
}

function output(id, value) {
  text(id + "-out", value);
  if (byId(id).type === "range") byId(id).setAttribute("aria-valuetext", value);
}

function dimensions(prefix) {
  const n = 2 ** Number(byId(prefix + "-n").value);
  const a = Number(byId(prefix + "-a").value) / 100;
  output(prefix + "-n", integer.format(n));
  output(prefix + "-a", a.toFixed(2));
  return { n, a, d: Math.ceil(n ** a) };
}

// Schematic grids grow logarithmically. The labels carry the exact dimensions.
function drawIntermediate(svg, size, square) {
  const cells = Math.min(size, Math.ceil(Math.log2(size)) + 3);
  const side = 32 + 6 * Math.log2(size);
  const step = side / cells;
  const columns = square ? cells : 1;
  const width = square ? side : 14;
  const grid = document.createDocumentFragment();
  for (let row = 0; row < cells; row++) {
    for (let col = 0; col < columns; col++) {
      const rect = document.createElementNS(svg.namespaceURI, "rect");
      rect.setAttribute("x", (120 - width) / 2 + col * width / columns);
      rect.setAttribute("y", (120 - side) / 2 + row * step);
      rect.setAttribute("width", width / columns - 1);
      rect.setAttribute("height", step - 1);
      rect.setAttribute("fill", square ? (row === col ? "#a0643c" : "#ebcfb5") : "#5269c8");
      grid.append(rect);
    }
  }
  svg.replaceChildren(grid);
}

function renderChain() {
  const n = 2 ** Number(byId("size-n").value);
  const width = byId("size-d");
  const d = Math.min(n, Number(width.value));
  width.max = n;
  width.value = d;
  output("size-n", integer.format(n));
  output("size-d", integer.format(d));
  text("linear-shape", integer.format(d) + " × 1");
  text("softmax-shape", integer.format(n) + " × " + integer.format(n));
  text("linear-cost", integer.format(2 * n * d) + " multiplications");
  text("softmax-cost", integer.format(n * n * d) + " multiplications");
  text("chain-output", integer.format(n) + " × 1");
  const [vector, matrix] = document.querySelectorAll("#contraction .compare-shape");
  drawIntermediate(vector, d, false);
  drawIntermediate(matrix, n, true);
  text("entry-ratio", (n * n / d).toLocaleString("en", { maximumFractionDigits: 1 }) + "×");
}

function renderScores() {
  const x = Number(byId("score-x").value) / 10;
  const shift = Number(byId("score-shift").value) / 10;
  const families = {
    same: [1, "x, x", "One exp/log gate. The two nonzero score-difference functions are identical."],
    double: [2, "x, 2x", "One exp/log gate. Compute exp(x), then square it to obtain exp(2x)."],
    root: [Math.SQRT2, "x, √2 x", "Two exp/log gates. The difference functions have no nontrivial relation with rational coefficients."]
  };
  const [factor, differences, explanation] = families[byId("score-family").value];
  output("score-x", x.toFixed(2));
  output("score-shift", shift.toFixed(2));
  const scores = [shift, shift + x, shift + factor * x];
  const weights = scores.map(score => Math.exp(score - Math.max(...scores)));
  const total = weights.reduce((sum, weight) => sum + weight, 0);
  byId("probabilities").replaceChildren(...weights.map((weight, index) => {
    const row = document.createElement("div");
    row.className = "prob-row";
    const score = document.createElement("span");
    score.textContent = "s" + (index + 1) + " = " + scores[index].toFixed(2);
    const track = document.createElement("div");
    const fill = document.createElement("div");
    track.className = "prob-track";
    fill.className = "prob-fill";
    const probability = (100 * weight / total).toFixed(1) + "%";
    fill.style.width = probability;
    track.setAttribute("aria-hidden", "true");
    track.append(fill);
    const label = document.createElement("span");
    label.textContent = probability;
    row.append(score, track, label);
    return row;
  }));
  text("score-difference", "Differences from the first score · " + differences);
  text("score-proof", explanation);
}

function renderRectangular() {
  const { n, a, d } = dimensions("rect");
  const width = a.toFixed(2);
  text("rect-input", n + " × " + d + " each");
  text("rect-score", n + " × " + n);
  text("rect-output", n + " × 1");
  text("rect-exp", "ω(1, " + width + ", 1)");
  text("rect-quad", "ω(1, " + width + ", " + width + ")");
}

function renderCacheLayer(n, edited, second) {
  const total = n * (n + 1) / 2;
  // Causal masking leaves n cells in the union of the edited row and column.
  const count = second ? total - edited * (edited + 1) / 2 : n;
  const svg = document.createElementNS("http://www.w3.org/2000/svg", "svg");
  svg.setAttribute("viewBox", "0 0 250 257");
  svg.setAttribute("role", "img");
  svg.setAttribute("aria-label", count + " of " + total + " causal scores may change. Rows are queries and columns are keys. Edited token: " + (edited + 1));
  const step = 220 / n;
  const gridX = 28;
  const gridY = 35;
  const markerX = gridX + edited * step + (step - 2) / 2;
  const marker = document.createElementNS(svg.namespaceURI, "path");
  marker.setAttribute("d", "M" + (markerX - 5) + ",23 h10 l-5,8 z");
  marker.setAttribute("class", "edit-marker");
  svg.append(marker);
  for (const [label, x, y, rotation] of [["Key", 138, 15, 0], ["Query", 13, 145, -90]]) {
    const axis = document.createElementNS(svg.namespaceURI, "text");
    axis.setAttribute("x", x);
    axis.setAttribute("y", y);
    axis.setAttribute("text-anchor", "middle");
    axis.setAttribute("class", "cache-axis");
    if (rotation) axis.setAttribute("transform", "rotate(" + rotation + " " + x + " " + y + ")");
    axis.textContent = label;
    svg.append(axis);
  }
  for (let i = 0; i < n; i++) {
    for (let j = 0; j <= i; j++) {
      const cell = document.createElementNS(svg.namespaceURI, "rect");
      cell.setAttribute("x", gridX + j * step);
      cell.setAttribute("y", gridY + i * step);
      cell.setAttribute("width", step - 2);
      cell.setAttribute("height", step - 2);
      const affected = second ? i >= edited : i === edited || j === edited;
      cell.setAttribute("fill", affected ? "#425bc2" : "#e4e8f7");
      svg.append(cell);
    }
  }
  const layer = second ? "second" : "first";
  byId("cache-" + layer + "-diagram").replaceChildren(svg);
  text("cache-" + layer + "-caption", count + " of " + total + " scores may change.");
}

function renderCache() {
  const n = Number(byId("cache-n").value);
  output("cache-n", n);
  const edit = byId("cache-edit");
  edit.max = n;
  const position = Number(edit.value);
  output("cache-edit", position);
  text("edit-position", position);
  renderCacheLayer(n, position - 1, false);
  renderCacheLayer(n, position - 1, true);
}

function initializeAtlas() {
  const controls = byId("filters");
  if (!controls) return;
  controls.hidden = false;
  const search = byId("result-search");
  const theme = controls.querySelector("[data-filter=theme]");
  const papers = [...document.querySelectorAll(".result")];
  const content = new Map(papers.map(paper => [paper, paper.textContent.toLowerCase()]));
  function filter() {
    const words = search.value.trim().toLowerCase().split(/\s+/);
    let count = 0;
    for (const paper of papers) {
      const match = (!theme.value || paper.dataset.theme === theme.value)
        && words.every(word => content.get(paper).includes(word));
      paper.hidden = !match;
      if (match) count++;
    }
    text("result-count", count + (count === 1 ? " paper" : " papers"));
    byId("no-results").hidden = count !== 0;
  }
  search.addEventListener("input", filter);
  theme.addEventListener("change", filter);
}

initializeAtlas();
if (typeof renderMathInElement === "function") {
  renderMathInElement(document.body, {
    delimiters: [{ left: "$$", right: "$$", display: true }, { left: "$", right: "$", display: false }],
    throwOnError: false
  });
}
if (byId("size-n")) listen(["size-n", "size-d"], renderChain);
if (byId("score-family")) listen(["score-family", "score-x", "score-shift"], renderScores);
if (byId("rect-n")) listen(["rect-n", "rect-a"], renderRectangular);
if (byId("cache-n")) listen(["cache-n", "cache-edit"], renderCache);

// Sweep a tube around the trefoil, then paint its mesh from back to front.
function drawKnot(angle) {
  const ctx = byId("knot").getContext("2d");
  const {sin, cos, PI} = Math;
  ctx.setTransform(2,0,0,2,0,0);
  ctx.clearRect(0,0,720,600);
  const path = t => {
    const x = sin(t) + 2*sin(2*t);
    const y = cos(t) - 2*cos(2*t);
    const z = -sin(3*t);
    return [x*cos(angle)-z*sin(angle),y,x*sin(angle)+z*cos(angle)];
  };
  const rings = 210, sides = 40;
  const mesh = [];
  for (let i = 0; i < rings; i++) {
    const t = 2*PI*i/rings;
    const center = path(t);
    const tangent = path(t+.001).map((v,k) => v-center[k]);
    const [a,b,c] = tangent.map(v => v/Math.hypot(...tangent));
    const d = Math.hypot(a,b);
    const ring = [];
    for (let j = 0; j < sides; j++) {
      const u = 2*PI*j/sides;
      const x = center[0] + .59*(-b*cos(u)-a*c*sin(u))/d;
      const y = center[1] + .59*(a*cos(u)-b*c*sin(u))/d;
      ring.push([x*cos(.24)-y*sin(.24),x*sin(.24)+y*cos(.24),center[2]+.59*d*sin(u)]);
    }
    mesh.push(ring);
  }
  const points = mesh.flat();
  const bounds = [0,1].map(k => {
    const coords = points.map(p => p[k]);
    const low = Math.min(...coords), high = Math.max(...coords);
    return {mid:(low+high)/2, span:high-low};
  });
  const scale = Math.min(694/bounds[0].span,580/bounds[1].span);
  const faces = [];
  mesh.forEach((ring,i) => {
    const next = mesh[(i+1)%rings];
    ring.forEach((point,j) => {
      const k = (j+1)%sides;
      const vertices = [point,next[j],next[k],ring[k]];
      faces.push({vertices,depth:vertices.reduce((sum,v)=>sum+v[2],0)/4,red:i<70});
    });
  });
  ctx.lineWidth = 1.25;
  ctx.lineJoin = "round";
  for (const {vertices,red,depth} of faces.sort((a,b)=>a.depth-b.depth)) {
    ctx.beginPath();
    for (const [x,y] of vertices) ctx.lineTo(360+(x-bounds[0].mid)*scale,300+(y-bounds[1].mid)*scale);
    ctx.closePath();
    ctx.fillStyle = red ? (depth>0 ? "#ff784f" : "#f85b36") : (depth>0 ? "#fffaf0" : "#e5e2da");
    ctx.strokeStyle = red ? "#8e220e" : "#252421";
    ctx.fill();
    ctx.stroke();
  }
}

function drawStudyPreview(canvas,index) {
  const ctx = canvas.getContext("2d");
  ctx.scale(2,2);
  ctx.strokeStyle = "#272623";
  ctx.lineWidth = 1.25;
  if (index === 0) {
    for (let i=0;i<10;i++) {
      ctx.beginPath();
      for (let x=0;x<=190;x++) {
        const v = x/190;
        ctx.lineTo(55+x,110-90*v**(.4+i*.35));
      }
      ctx.stroke();
    }
  } else if (index === 1) {
    for (let layer=0;layer<4;layer++) {
      const y = 74-layer*18;
      ctx.beginPath();
      ctx.moveTo(150,y);
      ctx.lineTo(222,y+19);
      ctx.lineTo(150,y+39);
      ctx.lineTo(78,y+19);
      ctx.closePath();
      ctx.fillStyle = layer===2 ? "#252421" : "#f6c7b1";
      ctx.fill();
      ctx.stroke();
    }
  } else if (index === 2) {
    for (let i=0;i<13;i++) {
      for (let j=0;j<7;j++) {
        ctx.beginPath();
        ctx.arc(60+i*15,20+j*15,2+4*Math.abs(Math.cos(i*.38-j*.56)),0,2*Math.PI);
        ctx.fillStyle = "#262624";
        ctx.fill();
      }
    }
  } else {
    for (let i=0;i<8;i++) {
      for (let j=0;j<=i;j++) {
        ctx.fillStyle = j===2 || i===2 ? "#292822" : "#29282255";
        ctx.fillRect(70+j*20,14+i*13,17,10);
      }
    }
  }
}

function growthExponents(a) {
  const softmax = a <= .5 ? 2 : 2 + (2*a-1)**2 / (4*a);
  return [2+a, softmax, 1+a+a*a/4];
}

function renderGrowth() {
  const a = Number(byId("growth-width").value) / 100;
  output("growth-width", a.toFixed(2));
  const values = growthExponents(a);
  ["direct-exp","fast-exp","poly-exp"].forEach((id,i) => text(id,values[i].toFixed(3)));
  text("curve-note", a === 1 ? "At square width, both attention exponents meet at 2.25." :
    a <= .5 ? "The softmax curve stays flat at 2 until the width reaches √N." :
    "Above √N, the softmax exponent increases toward 2.25.");
  const canvas = byId("growth-plot");
  const w = canvas.clientWidth, h = canvas.clientHeight;
  if (!w || !h) return;
  const scale = window.devicePixelRatio || 1;
  canvas.width = Math.round(w * scale);
  canvas.height = Math.round(h * scale);
  const ctx = canvas.getContext("2d");
  ctx.scale(scale,scale);
  const x = v => 38 + (w-54)*v;
  const y = v => h-32 - (h-55)*(v-1)/2;
  ctx.font = '12px "DM Sans", sans-serif';
  ctx.fillStyle = "#555e7d";
  ctx.textAlign = "right";
  for (let tick = 1; tick <= 3; tick += .5) {
    ctx.fillText(tick.toFixed(1), 29, y(tick)+4);
    ctx.fillStyle = "#e1e4f0";
    ctx.fillRect(x(0),y(tick),x(1)-x(0),1);
    ctx.fillStyle = "#555e7d";
  }
  ctx.textAlign = "center";
  for (let tick = 0; tick <= 1; tick += .25) ctx.fillText(String(tick),x(tick),h-9);
  ctx.setLineDash([4,4]);
  ctx.strokeStyle = "#69718c";
  ctx.beginPath();
  ctx.moveTo(x(a),y(1));
  ctx.lineTo(x(a),y(3));
  ctx.stroke();
  ctx.setLineDash([]);
  ["#c95c30","#354ed0","#8952b1"].forEach((color,i) => {
    ctx.beginPath();
    for (let step = 0; step <= 200; step++) {
      const v = step/200;
      ctx.lineTo(x(v),y(growthExponents(v)[i]));
    }
    ctx.strokeStyle = color;
    ctx.lineWidth = 3;
    ctx.stroke();
    ctx.beginPath();
    ctx.arc(x(a),y(values[i]),5.6,0,2*Math.PI);
    ctx.fillStyle = color;
    ctx.fill();
    ctx.strokeStyle = "white";
    ctx.lineWidth = 2;
    ctx.stroke();
  });
}

function selectTensorTerms(selected) {
  const first = selected !== "second", second = selected !== "first";
  const slices = byId("slices");
  slices.replaceChildren();
  for (let k = 0; k < 2; k++) {
    const plane = document.createElement("div");
    const label = document.createElement("strong");
    label.textContent = "Slice " + (k+1);
    plane.append(label);
    for (let index = 0; index < 4; index++) {
      const active = k === 0 ? first && index === 0 : second && index === 3;
      const cell = document.createElement("span");
      cell.textContent = active ? "1" : "0";
      if (active) cell.className = "filled";
      plane.append(cell);
    }
    slices.append(plane);
  }
  const terms = [];
  if (first) terms.push("e₁ ⊗ e₁ ⊗ e₁");
  if (second) terms.push("e₂ ⊗ e₂ ⊗ e₂");
  text("rank-formula",terms.join(" + "));
  text("rank-value","Rank " + terms.length);
  for (const button of document.querySelectorAll("[data-term]")) {
    button.setAttribute("aria-pressed",String(button.dataset.term === selected));
  }
}

if (byId("growth-plot")) {
  let angle = .25;
  drawKnot(angle);
  byId("rotate-knot").addEventListener("click", () => {
    angle += Math.PI / 6;
    drawKnot(angle);
  });
  document.querySelectorAll(".study-grid canvas").forEach(drawStudyPreview);
  listen(["growth-width"],renderGrowth);
  new ResizeObserver(renderGrowth).observe(byId("growth-plot"));
  for (const button of document.querySelectorAll("[data-term]")) {
    button.addEventListener("click",() => selectTensorTerms(button.dataset.term));
  }
  selectTensorTerms("both");
}
