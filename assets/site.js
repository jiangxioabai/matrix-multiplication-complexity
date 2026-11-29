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

function renderChain() {
  const { n, a, d } = dimensions("size");
  const softmax = document.querySelector("[name=contraction]:checked").value === "softmax";
  const formula = document.querySelector("#contraction .experiment-body .formula");
  const stages = softmax
    ? [["Queries × keys", n + " × " + d + " by " + d + " × " + n], ["Row normalization", n + " × " + n + " scores"], ["Weighted output", n + " × 1"]]
    : [["Keys × values", d + " × " + n + " by " + n + " × 1"], ["Queries × summary", n + " × " + d + " by " + d + " × 1"], ["Output", n + " × 1"]];
  const expression = softmax ? "\\operatorname{softmax}(QK^\\top)v" : "QK^\\top v=Q(K^\\top v)";
  if (window.katex) katex.render(expression, formula, { throwOnError: false });
  else formula.textContent = softmax ? "softmax(QKᵀ)v" : "QKᵀv = Q(Kᵀv)";
  byId("chain-steps").replaceChildren(...stages.map(([label, shape]) => {
    const stage = document.createElement("div");
    const heading = document.createElement("b");
    const detail = document.createElement("span");
    heading.textContent = label;
    detail.textContent = shape;
    stage.append(heading, detail);
    return stage;
  }));
  if (softmax) {
    text("chain-cost", "Direct score formation uses " + integer.format(n * n * d) + " scalar multiplications.");
    text("chain-note", "The illustrative count is for ordinary dot products. The optimal symbolic exponent in the exact circuit model is ω(1, " + a.toFixed(2) + ", 1).");
  } else {
    text("chain-cost", "The two contractions use " + integer.format(2 * n * d) + " scalar multiplications.");
    text("chain-note", "The useful intermediate has only " + integer.format(d) + " entries. The two products cost O(Nd) arithmetic operations.");
  }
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

function renderCache() {
  const n = Number(byId("cache-n").value);
  const second = byId("cache-layer").value === "2";
  const count = second ? n * (n + 1) / 2 : n;
  output("cache-n", n);
  const svg = document.createElementNS("http://www.w3.org/2000/svg", "svg");
  svg.setAttribute("viewBox", "0 0 220 220");
  svg.setAttribute("role", "img");
  svg.setAttribute("aria-label", count + " of " + (n * (n + 1) / 2) + " causal scores potentially depend on the edit.");
  const step = 220 / n;
  for (let i = 0; i < n; i++) {
    for (let j = 0; j <= i; j++) {
      const cell = document.createElementNS(svg.namespaceURI, "rect");
      cell.setAttribute("x", j * step);
      cell.setAttribute("y", i * step);
      cell.setAttribute("width", step - 2);
      cell.setAttribute("height", step - 2);
      cell.setAttribute("fill", second || j === 0 ? "#36765c" : "#dee6d9");
      svg.append(cell);
    }
  }
  byId("cache-diagram").replaceChildren(svg);
  text("cache-caption", count + " scores can depend on the edit.");
}

function initializeAtlas() {
  const controls = byId("filters");
  if (!controls) return;
  controls.hidden = false;
  const search = byId("result-search");
  const filters = [...controls.querySelectorAll("[data-filter]")];
  const papers = [...document.querySelectorAll(".result")];
  const content = new Map(papers.map(paper => [paper, paper.textContent.toLowerCase()]));
  function filter() {
    const words = search.value.trim().toLowerCase().split(/\s+/);
    let count = 0;
    for (const paper of papers) {
      const match = filters.every(({ value, dataset }) => {
        const entry = paper.dataset[dataset.filter];
        return !value || (dataset.filter === "tools" ? entry.split(" ").includes(value) : entry === value);
      }) && words.every(word => content.get(paper).includes(word));
      paper.hidden = !match;
      if (match) count++;
    }
    text("result-count", count + (count === 1 ? " paper" : " papers"));
    byId("no-results").hidden = count !== 0;
  }
  search.addEventListener("input", filter);
  filters.forEach(select => select.addEventListener("change", filter));
  byId("clear-filters").addEventListener("click", () => {
    search.value = "";
    filters.forEach(select => { select.value = ""; });
    filter();
    search.focus();
  });
}

initializeAtlas();
if (typeof renderMathInElement === "function") {
  renderMathInElement(document.body, {
    delimiters: [{ left: "$$", right: "$$", display: true }, { left: "$", right: "$", display: false }],
    throwOnError: false
  });
}
if (byId("size-n")) {
  listen(["size-n", "size-a"], renderChain);
  document.querySelectorAll("[name=contraction]").forEach(radio => radio.addEventListener("change", renderChain));
  listen(["score-family", "score-x", "score-shift"], renderScores);
  listen(["rect-n", "rect-a"], renderRectangular);
  listen(["cache-n", "cache-layer"], renderCache);
}
