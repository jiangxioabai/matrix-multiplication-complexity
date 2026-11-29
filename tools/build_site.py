"""Build the checked-in GitHub Pages documents using only the Python standard library."""
import json
import re
from html import escape
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SITE = "https://jiangxioabai.github.io/matrix-multiplication-complexity/"
REPO = "https://github.com/jiangxioabai/matrix-multiplication-complexity"
FOUNDATION = "https://openreview.net/forum?id=uZLZCV3OA6"
SPECTRUM = "https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/README.md"
EXPONENTS = "https://raw.githubusercontent.com/openai/math/main/lean/docs/107.md"
DATA = json.loads((ROOT / "content/results.json").read_text(encoding="utf-8"))
PAPERS = DATA["papers"]
THEMES = DATA["themes"]
TOOLS = DATA["tools"]
for paper in PAPERS:
    source = (ROOT / "preprints" / paper["id"] / "index.html").read_text(encoding="utf-8")
    paper["title"] = re.search(r"<title>(.*?)</title>", source)[1]
    paper["path"] = f'preprints/{paper["id"]}/'


def write(path, text):
    target = ROOT / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(text, encoding="utf-8")


def page(title, slug, body, scripts=""):
    name = "Matrix Multiplication and the Complexity of Attention"
    links = [
        ("", "Overview"), ("results/", "Theorem Atlas"), ("foundations/", "Foundations")
    ]
    base = "../" if slug else ""
    nav = ""
    for url, label in links:
        current = ' aria-current="page"' if slug == url else ""
        nav += f'<a href="{base or "./"}{url}"{current}>{label}</a>'
    return f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="description" content="Exact and approximate arithmetic complexity of attention, learning, prediction, and verification.">
<meta name="theme-color" content="#f9f8f3">
<title>{title} · {name}</title>
<link rel="canonical" href="{SITE + slug}">
<link rel="icon" href="{base}assets/matrix-mark.svg" type="image/svg+xml">
<link rel="stylesheet" href="{base}assets/vendor/katex/katex.min.css">
<link rel="stylesheet" href="{base}assets/site.css">
<script defer src="{base}assets/vendor/katex/katex.min.js"></script>
<script defer src="{base}assets/vendor/katex/auto-render.min.js"></script>
<script defer src="{base}assets/site.js"></script>
{scripts}
</head>
<body>
<a class="skip" href="#main">Skip to content</a>
<header class="top"><div class="wrap top-inner">
<a class="brand" href="{base or './'}"><img src="{base}assets/matrix-mark.svg" alt=""> <span>Matrix Multiplication<br><small>&amp; the Complexity of Attention</small></span></a>
<nav aria-label="Primary navigation">{nav}<a class="github" href="{REPO}">GitHub</a></nav>
</div></header>
{body}
<footer class="footer"><div class="wrap footer-inner">
<div><b>{name}</b><p>Tao Jiang and Minbo Gao · Institute of Software, Chinese Academy of Sciences</p></div>
<a href="{REPO}">Source and paper index</a>
</div></footer>
</body></html>"""


def diagram():
    return """<svg viewBox="0 0 530 510" class="hero-diagram" role="img" aria-labelledby="diagram-title diagram-desc">
<title id="diagram-title">Two ways of contracting a query, key and value chain</title>
<desc id="diagram-desc">Without softmax, keys and values contract first. With row softmax, the standard evaluation contracts queries and keys and applies a nonlinearity before combining the values.</desc>
<defs>
 <pattern id="grid" width="30" height="30" patternUnits="userSpaceOnUse"><path d="M30 0H0V30" fill="none" stroke="#d9e1d6" stroke-width="1"/></pattern>
 <pattern id="cells" width="17" height="17" patternUnits="userSpaceOnUse"><path d="M17 0H0V17" fill="none" stroke="currentColor" stroke-opacity=".65"/></pattern>
 <marker id="point" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="6" markerHeight="6" orient="auto"><path d="M0 0L8 4L0 8Z" fill="#537467"/></marker>
 <symbol id="q" viewBox="0 0 68 68"><rect width="68" height="68" fill="currentColor" fill-opacity=".09"/><rect x="17" y="17" width="17" height="17" fill="currentColor" fill-opacity=".32"/><rect x="34" y="34" width="17" height="17" fill="currentColor" fill-opacity=".20"/><rect width="68" height="68" fill="url(#cells)" stroke="currentColor"/></symbol>
 <symbol id="v" viewBox="0 0 17 68"><rect width="17" height="68" fill="currentColor" fill-opacity=".20"/><rect y="17" width="17" height="17" fill="currentColor" fill-opacity=".40"/><rect width="17" height="68" fill="url(#cells)" stroke="currentColor"/></symbol>
</defs>
<rect x=".5" y=".5" width="529" height="509" fill="#eff2e9" stroke="#c8d4c8"/>
<rect x="1" y="1" width="528" height="508" fill="url(#grid)"/>
<path d="M38 238H492" fill="none" stroke="#9fb4a7"/>
<g fill="#234c3f" font-size="16" font-weight="600">
<text x="38" y="53">Linear contraction</text><text x="38" y="277">Softmax contraction</text>
</g>
<g fill="#426959" font-size="13"><text x="38" y="77">Contract keys with values first.</text><text x="38" y="301">Normalize the scores across each row.</text></g>
<g fill="none" stroke="#537467" stroke-width="1.35" marker-end="url(#point)">
<path d="M199 142H235"/><path d="M331 142H409"/><path d="M206 365H240"/><path d="M374 365H414"/>
</g>
<g style="color:#3c735c">
<use href="#q" x="54" y="112" width="51" height="68"/><use href="#v" x="137" y="112" width="17" height="68"/>
<use href="#v" x="247" y="124" width="17" height="51"/><use href="#q" x="285" y="110" width="34" height="68"/>
<use href="#v" x="425" y="112" width="17" height="68"/>
<use href="#q" x="54" y="330" width="51" height="68"/><use href="#q" x="126" y="330" width="68" height="68"/>
<use href="#v" x="425" y="330" width="17" height="68"/>
</g>
<use href="#q" x="254" y="330" width="68" height="68" style="color:#a15a37"/>
<use href="#v" x="345" y="330" width="17" height="68" style="color:#3c735c"/>
<g fill="#284f42" font-size="14" text-anchor="middle" font-family="Georgia,serif">
<text x="78" y="205">Kᵀ</text><text x="146" y="205">v</text><text x="255" y="205">Kᵀv</text><text x="302" y="205">Q</text><text x="434" y="205">output</text>
<text x="79" y="422">Q</text><text x="160" y="422">Kᵀ</text><text x="287" y="422">softmax</text><text x="354" y="422">v</text><text x="434" y="422">output</text>
</g>
<text x="38" y="476" fill="#426959" font-size="13">Same output shape. Different arithmetic complexity.</text>
</svg>"""


def paper_links(paper, root=""):
    path = root + paper["path"]
    return f'<a href="{path}">Abstract</a><a href="{path}paper.pdf">PDF</a><a href="{path}#citation">BibTeX</a>'


def atlas_entry(paper):
    tags = " ".join(paper["tools"])
    return f"""<article class="result" id="{paper['id']}" data-theme="{paper['theme']}" data-model="{paper['model']}" data-kind="{paper['kind']}" data-tools="{tags}">
<p class="label">{THEMES[paper['theme']]}</p><h2>{paper['title']}</h2>
<p class="result-question">{paper['question']}</p>
<div class="statement"><p class="label">Main result</p><p>{paper['theorem']}</p></div>
<dl class="fields">
<div><dt>Model and scope</dt><dd><strong>{paper['model']}.</strong> {paper['scope']}</dd></div>
<div><dt>Benchmark or prior work</dt><dd>{paper['baseline']}</dd></div>
<div><dt>Proof ingredients</dt><dd>{paper['proof']}</dd></div>
{f"<div><dt>Open question</dt><dd>{paper['open']}</dd></div>" if 'open' in paper else ""}
</dl>
<div class="result-foot"><span>{paper['reference']}</span><div class="inline-links">{paper_links(paper, '../')}</div></div>
</article>"""


def select(field, label, options):
    items = "".join(f'<option value="{escape(key)}">{escape(value)}</option>' for key, value in options.items())
    return f'<label>{label}<select data-filter="{field}"><option value="">All</option>{items}</select></label>'


def results():
    filters = select("theme", "Research theme", THEMES)
    for field, label in [("model", "Computational model"), ("kind", "Result type")]:
        options = sorted({paper[field] for paper in PAPERS})
        filters += select(field, label, {option: option for option in options})
    filters += select("tools", "Proof tool", TOOLS)
    return f"""<main id="main" class="wrap inner atlas">
<header class="page-intro"><p class="label">Research results</p><h1>Theorem Atlas</h1>
<p>Browse the main results by problem, computational model, and proof technique. Each entry gives its scope and a reference to the theorem in the paper.</p></header>
<aside class="foundation-link"><a href="../#exact-softmax">Exact softmax benchmark</a> <span>The separately cited anonymous manuscript and its hypotheses.</span></aside>
<div class="filters" id="filters" hidden>
<label class="query">Search results<input id="result-search" type="search" placeholder="Search by title, theorem, or keyword"></label>
{filters}<button id="clear-filters" type="button">Clear filters</button>
</div>
<p class="muted" id="result-count" role="status">{len(PAPERS)} papers</p>
<p class="empty" id="no-results" hidden>No papers match these filters.</p>
{''.join(map(atlas_entry, PAPERS))}
</main>"""


def foundation_page():
    notes = {
        "circuits": (
            "A real arithmetic circuit is a directed acyclic graph of scalar operations. Its size counts operation gates. An extended circuit in this series also permits exp and log where defined. Upper and lower bounds refer to this exact arithmetic model.",
            "An algorithm may reuse intermediate scalars arbitrarily. A size lower bound therefore applies even if it evaluates attention without forming the score matrix."),
        "rank": (
            r"The rank of a bilinear map $T(x,y)$ is the least number of terms $\ell_i(x)m_i(y)z_i$ that sum to $T$. Border rank permits limits of maps with that many terms.",
            "A mixed derivative often isolates the part of a gate computation that couples two inputs. Counting these terms gives rank bounds. Limits of such certificates give border rank in the verification and top-1 arguments."),
        "rectangular": (
            r"$\omega(a,b,c)$ is the infimum of the arithmetic exponents for multiplying an $N^a\!\times N^b$ matrix by an $N^b\!\times N^c$ matrix, with dimensions rounded up. Write $\omega=\omega(1,1,1)$.",
            "Different choices of kernel, batch size, and width expose different rectangular products. Symbolic exponents keep those results independent of numerical evaluations of the exponent."),
        "transcendence": (
            "Ax’s functional theorem bounds the algebraic dependence of functions and their exponentials in differential fields. The exp–log span argument uses it to constrain how a circuit can generate attention weights.",
            r"Row softmax is determined by differences $s_{ij}-s_{i1}$. For rational score families with variable values, their rational linear dimension modulo constants counts the necessary exp and log gates in the anonymous foundation result."),
        "differentiation": (
            "Automatic differentiation propagates derivatives through a circuit using its existing intermediate values. Mixed differentiation isolates interactions between two sets of variables.",
            r"Differentiating a scalar weighted sum in its value coordinates gives its weights. In several proofs, a suitable mixed derivative exposes a multiplication tensor that was absent from the output."),
        "reductions": (
            "A computational reduction converts solutions of one task into solutions of another, with a controlled cost and explicit domain assumptions.",
            r"Top-1 turns a bilinear inequality into the winning index of an inner-product competition. Verification and ridge use different certificates to expose a bilinear product."),
        "selection": (
            r"The real field with exponentiation, $\mathbb R_{\exp}$, is o-minimal. Definable choice selects witnesses to a definable relation. On suitable open cells those witnesses can be chosen smooth.",
            "An arbitrary preprocessing algorithm need not be smooth. The lifting arguments fix a circuit topology and select a smooth family of witnessing constants, then differentiate in the cache parameters."),
        "memory": (
            r"A two-level I/O model counts words moved between fast and slow memory. A forward-storage budget instead limits what the backward circuit may retain from the forward computation.",
            "The two models answer different questions. The I/O paper studies what a fixed schedule must transfer. The storage paper counts arithmetic needed to recover information missing from retained state.")
    }
    sections = []
    for key, label in TOOLS.items():
        definition, use = notes[key]
        papers = "".join(f'<a href="../results/#{p["id"]}">{p["short"]}</a>' for p in PAPERS if key in p["tools"])
        extra = f'<a href="{FOUNDATION}">Anonymous exact-softmax manuscript</a>' if key == "transcendence" else ""
        sections.append(f'<section class="foundation-section" id="{key}"><h2>{label}</h2><p>{definition}</p><p>{use}</p><div class="tool-links">{papers}{extra}</div></section>')
    contents = "".join(f'<a href="#{key}">{label}</a>' for key, label in TOOLS.items())
    return f"""<main id="main" class="wrap inner"><header class="page-intro">
<p class="label">Methods across the papers</p><h1>Mathematical Foundations</h1>
<p>The models and proof techniques that connect exact computation, small outputs, and matrix multiplication.</p></header>
<div class="foundation-grid"><nav class="contents" aria-label="On this page">{contents}</nav><div>{''.join(sections)}</div></div></main>"""


def landscape():
    theme_blocks = []
    questions = [
        "Which kernels or accuracy requirements change the arithmetic exponent?",
        "What can be reused, retained, or moved more cheaply?",
        "How much of a product is encoded by a scalar, an index, or a decision?",
        "What arithmetic can be shared across channels or examples?",
    ]
    heading_ids = ["theme-kernels", "theme-resources", "theme-prediction", "theme-learning"]
    legacy_ids = ["map-kernels", "map-resources", "map-prediction", "map-learning"]
    for (key, label), question, heading, legacy in zip(THEMES.items(), questions, heading_ids, legacy_ids):
        links = "".join(f'<li><a href="results/#{p["id"]}">{p["short"]}</a></li>' for p in PAPERS if p["theme"] == key)
        theme_blocks.append(f'<article id="{key}" class="theme"><span id="{legacy}"></span><h3 id="{heading}">{label}</h3><p>{question}</p><ul>{links}</ul></article>')
    return f"""<section id="research-map" class="section"><div class="wrap">
<div class="section-head"><div><p class="label">Research landscape</p><h2 id="map-title">Four ways to change the problem</h2></div>
<p>Change the kernel, the resources, the output, or the structure shared across inputs.</p></div>
<div class="themes">{''.join(theme_blocks)}</div>
<div id="connections" class="connections" aria-labelledby="connections-title">
<h3 class="sr-only" id="connections-title">Connections across the papers</h3>
<div><b>Proof dependency</b><p><a href="{FOUNDATION}">Exact softmax span theorem</a> supplies a lemma used by <a href="results/#unrestricted-attention-io">Attention I/O</a>.</p></div>
<div><b>Shared technique</b><p><a href="results/#preprocessed-softmax-attention">Preprocessing</a> and <a href="results/#exact-transformer-cache-updates">cache updates</a> use <a href="foundations/#selection">definable selection</a> to handle arbitrary fixed constants.</p></div>
<div><b>Thematic connection</b><p><a href="results/#exact-batched-top1">Top-1</a>, <a href="results/#exact-ridge-prediction">ridge prediction</a>, and <a href="results/#deterministic-matrix-product-verification">verification</a> ask how much arithmetic survives when the requested output is small.</p></div>
</div></div></section>"""


def home():
    rows = "".join(f'<li><div><a href="{p["path"]}">{p["title"]}</a><small>{THEMES[p["theme"]]}</small></div><div class="inline-links"><a href="results/#{p["id"]}">Result</a><a href="{p["path"]}paper.pdf">PDF</a><a href="{p["path"]}#citation">BibTeX</a></div></li>' for p in PAPERS)
    template = (ROOT / "content/home.html").read_text(encoding="utf-8")
    for key, value in {
        "__DIAGRAM__": diagram(), "__FOUNDATION__": FOUNDATION, "__LANDSCAPE__": landscape(),
        "__INDEX__": rows, "__SPECTRUM__": SPECTRUM, "__EXPONENTS__": EXPONENTS,
    }.items():
        template = template.replace(key, value)
    return template


def main():
    write("index.html", page("When Is Matrix Multiplication Unavoidable?", "", home()))
    write("results/index.html", page("Theorem Atlas", "results/", results()))
    write("foundations/index.html", page("Mathematical Foundations", "foundations/", foundation_page()))
    urls = ("", "results/", "foundations/", *(paper["path"] for paper in PAPERS))
    write("sitemap.xml", '<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
          + "".join(f"  <url><loc>{SITE + url}</loc></url>\n" for url in urls) + "</urlset>\n")


if __name__ == "__main__":
    main()
