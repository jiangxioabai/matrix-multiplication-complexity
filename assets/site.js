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
  text("linear-shape", integer.format(d) + " × 1");
  text("softmax-shape", integer.format(n) + " × " + integer.format(n));
  text("linear-cost", integer.format(2 * n * d) + " multiplications");
  text("softmax-cost", integer.format(n * n * d) + " multiplications");
  text("softmax-exponent", "ω(1, " + a.toFixed(2) + ", 1)");
  text("chain-output", "Both outputs have shape " + integer.format(n) + " × 1. The multiplication counts are for ordinary dot products in the indicated steps.");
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

function renderCacheLayer(n, second) {
  const count = second ? n * (n + 1) / 2 : n;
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
  const layer = second ? "second" : "first";
  byId("cache-" + layer + "-diagram").replaceChildren(svg);
  text("cache-" + layer + "-caption", count + " scores can change.");
}

function renderCache() {
  const n = Number(byId("cache-n").value);
  output("cache-n", n);
  renderCacheLayer(n, false);
  renderCacheLayer(n, true);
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
if (byId("size-n")) listen(["size-n", "size-a"], renderChain);
if (byId("score-family")) listen(["score-family", "score-x", "score-shift"], renderScores);
if (byId("rect-n")) listen(["rect-n", "rect-a"], renderRectangular);
if (byId("cache-n")) listen(["cache-n"], renderCache);
