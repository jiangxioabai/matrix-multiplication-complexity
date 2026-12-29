"""Build the checked-in GitHub Pages documents using only the Python standard library."""
import hashlib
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
LEAN = json.loads((ROOT / "content/lean-release.json").read_text(encoding="utf-8"))
RELEASE = f"{REPO}/releases/tag/{LEAN['tag']}"
PROOF_ROOT = f"{REPO}/blob/{LEAN['source']}/formalization"
LEAN_GUIDE = ('<strong>Grade A</strong> proofs use the paper’s assumptions. '
              '<strong>Grade B</strong> proofs also rely on named external theorems. '
              f'<a href="{RELEASE}">Release notes and checksums</a>')
THEMES = DATA["themes"]
TOOLS = DATA["tools"]
for paper in PAPERS:
    source = (ROOT / "preprints" / paper["id"] / "index.html").read_text(encoding="utf-8")
    paper["title"] = re.search(r"<title>(.*?)</title>", source)[1]
    paper["grade"] = None
    if paper["id"] in LEAN["papers"]:
        proof = LEAN["papers"][paper["id"]]
        grade = proof["grade"]
        if grade not in ("A", "B"):
            raise ValueError(f"Unverified paper {paper['id']}")
        paper["grade"] = grade
        paper["entry"] = proof["entry"]
    paper["path"] = f'preprints/{paper["id"]}/'


def write(path, text):
    target = ROOT / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(text, encoding="utf-8")


def page(title, slug, body, scripts=""):
    name = "Matrix Multiplication and the Complexity of Attention"
    links = [
        ("", "Overview"), ("results/", "Results"), ("foundations/", "Foundations")
    ]
    base = "../" if slug else ""
    credit = """<div class="wrap footer-credit">
  <p>The organization and presentation of this overview were inspired by <a href="https://liuchliuch.github.io/countinglib/#research">CountingLib</a>.</p>
</div>""" if not slug else ""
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
<meta name="theme-color" content="#faf8f3">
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
<a class="brand" href="{base or './'}"><img src="{base}assets/matrix-mark.svg" alt=""> <span>Matrix Complexity</span></a>
<nav aria-label="Primary navigation">{nav}<a class="github" href="{REPO}">GitHub ↗</a></nav>
</div></header>
{body}
<footer class="footer"><div class="wrap footer-inner">
<div><b>{name}</b><p>Tao Jiang and Minbo Gao · Institute of Software, Chinese Academy of Sciences</p></div>
<a href="{REPO}">Source and paper index</a>
</div>{credit}</footer>
</body></html>"""


def lean_links(paper):
    if not paper["grade"]:
        return ""
    key = paper["id"]
    filename = f"{key}-lean.zip"
    download = f"{REPO}/releases/download/{LEAN['tag']}/{filename}"
    source = f"{PROOF_ROOT}/MatrixComplexityLean/{paper['entry']}.lean#L1"
    return (f'<a class="lean-download" href="{download}">Lean formalization (.zip)</a>'
            f'<a class="lean-link" href="{source}">Lean source</a>'
            f'<a class="lean-grade" href="{PROOF_ROOT}/coverage.md#{key}" title="Coverage, assumptions and theorem statements">Grade {paper["grade"]}</a>')


def update_paper_links(paper):
    if not paper["grade"]:
        return
    path = ROOT / paper["path"] / "index.html"
    source = path.read_text(encoding="utf-8")
    note = escape(LEAN["papers"][paper["id"]]["note"])
    section = (f'<div class="lean-files">\n'
               f'        <div class="lean-actions">{lean_links(paper)}</div>\n'
               f'        <p>{note}</p>\n'
               f'      </div>')
    pattern = r'<div class="lean-files">.*?\n      </div>'
    if re.search(pattern, source, re.S):
        updated = re.sub(pattern, lambda _: section, source, count=1, flags=re.S)
    else:
        updated, n = re.subn(r'(<div class="paper-links">.*?</div>)',
                             lambda m: m[1] + "\n      " + section, source, count=1, flags=re.S)
        if n != 1:
            raise ValueError(f"Missing paper links in {path}")
    if source != updated:
        write(path, updated)


def paper_links(paper, root=""):
    path = root + paper["path"]
    links = f'<a href="{path}">Abstract</a><a href="{path}paper.pdf">PDF</a><a href="{path}#citation">BibTeX</a>'
    if paper["grade"]:
        links += f'<span class="lean-actions">{lean_links(paper)}</span>'
    return links


def atlas_entry(paper):
    foundations = " · ".join(f'<a href="../foundations/#{key}">{TOOLS[key]}</a>' for key in paper["tools"])
    return f"""<article class="result" id="{paper['id']}" data-theme="{paper['theme']}">
<p class="label">{THEMES[paper['theme']]}</p><h2><a href="../{paper['path']}">{paper['title']}</a></h2>{f'<p class="muted">{escape(paper["byline"])}</p>' if "byline" in paper else ""}
<p class="result-question">{escape(paper['question'])}</p>
<div class="statement"><p class="label">Main result</p><p>{escape(paper['theorem'])}</p></div>
<details class="proof-details"><summary>Assumptions, proof and related work</summary>
<dl class="fields">
<div><dt>Model and scope</dt><dd><strong>{escape(paper['model'])}.</strong> {escape(paper['scope'])}</dd></div>
<div><dt>Benchmark or prior work</dt><dd>{escape(paper['baseline'])}</dd></div>
<div><dt>Proof ingredients</dt><dd>{escape(paper['proof'])}</dd></div>
{f"<div><dt>Open question</dt><dd>{escape(paper['open'])}</dd></div>" if 'open' in paper else ""}
</dl>
<p class="result-methods"><strong>Related foundations</strong> {foundations}</p></details>
<div class="result-foot"><span>{escape(paper['reference'])}</span><div class="inline-links">{paper_links(paper, '../')}</div></div>
</article>"""


def results():
    options = "".join(f'<option value="{escape(key)}">{escape(label)}</option>' for key, label in THEMES.items())
    return f"""<main id="main" class="wrap inner atlas">
<header class="page-intro"><h1>Results</h1>
<p>Main results by research theme, with their assumptions and theorem references.
Each paper has a separate Lean 4 download.</p>
<p class="lean-guide">{LEAN_GUIDE}</p></header>
<aside class="foundation-link"><a href="../#exponents">Exponent curves</a><a href="../#exact-softmax">Exact softmax benchmark</a><a href="#rectangular">Rectangular exponent comparison</a><a href="../foundations/">Mathematical Foundations</a></aside>
<div class="filters" id="filters" hidden>
<label class="query">Search results<input id="result-search" type="search" placeholder="Search by title, theorem, or keyword"></label>
<label>Research theme<select data-filter="theme"><option value="">All themes</option>{options}</select></label>
</div>
<p class="muted" id="result-count" role="status">{len(PAPERS)} papers</p>
<p class="empty" id="no-results" hidden>No papers match these filters.</p>
{''.join(map(atlas_entry, PAPERS))}
{(ROOT / "content/rectangular.html").read_text(encoding="utf-8")}
<aside class="foundation-link" id="research-background">
<span>The I/O and numerical exponent results identify their dependencies on the <a href="{SPECTRUM}">square-exponent preprint</a> and the <a href="{EXPONENTS}">rectangular exponent results</a>.</span>
</aside>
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
        demo = (ROOT / "content/score-differences.html").read_text(encoding="utf-8") if key == "transcendence" else ""
        sections.append(f'<section class="foundation-section" id="{key}"><h2>{label}</h2><p>{definition}</p><p>{use}</p><div class="tool-links">{papers}{extra}</div>{demo}</section>')
    contents = "".join(f'<a href="#{key}">{label}</a>' for key, label in TOOLS.items())
    return f"""<main id="main" class="wrap inner"><header class="page-intro">
<p class="label">Methods across the papers</p><h1>Mathematical Foundations</h1>
<p>The models and proof techniques that connect exact computation, small outputs, and matrix multiplication.</p></header>
<div class="foundation-grid"><nav class="contents" aria-label="On this page">{contents}</nav><div>{''.join(sections)}</div></div></main>"""


def landscape():
    theme_blocks = []
    heading_ids = ["theme-kernels", "theme-resources", "theme-prediction", "theme-learning"]
    legacy_ids = ["map-kernels", "map-resources", "map-prediction", "map-learning"]
    for (key, label), heading, legacy in zip(THEMES.items(), heading_ids, legacy_ids):
        rows = []
        for paper in PAPERS:
            if paper["theme"] != key:
                continue
            rows.append(f'<li><a href="{paper["path"]}">{paper["title"]}</a>'
                        f'<div class="inline-links">{paper_links(paper)}</div></li>')
        theme_blocks.append(f'<article id="{key}" class="theme"><span id="{legacy}"></span>'
                            f'<h3 id="{heading}">{label}</h3><ul class="paper-list">{"".join(rows)}</ul></article>')
    return f"""<section id="research-map" class="section"><div class="wrap">
<h2 id="map-title">Research papers</h2>
<p class="lean-guide">{LEAN_GUIDE}</p>
<div class="themes">{''.join(theme_blocks)}</div>
<div class="inline-links research-links" id="paper-index">
<a href="results/">Browse all results</a>
<a href="results/#rectangular" id="rectangular">Explore rectangular exponents</a>
<a href="foundations/#score-differences" id="score-differences">Explore score differences</a>
</div>
</div></section>"""


def home():
    template = (ROOT / "content/home.html").read_text(encoding="utf-8")
    for key, value in {
        "__FOUNDATION__": FOUNDATION, "__LANDSCAPE__": landscape(),
    }.items():
        template = template.replace(key, value)
    return template


def main():
    for paper in PAPERS:
        update_paper_links(paper)
    write("index.html", page("When Is Matrix Multiplication Unavoidable?", "", home()))
    write("results/index.html", page("Results", "results/", results()))
    write("foundations/index.html", page("Mathematical Foundations", "foundations/", foundation_page()))
    # Give changed assets a fresh URL even when the previous release is cached.
    versions = {}
    for name in ("site.css", "pages.css", "site.js", "matrix-mark.svg"):
        asset = ROOT / "assets" / name
        versions[name] = hashlib.sha256(asset.read_text(encoding="utf-8").encode()).hexdigest()[:12]
    def versioned(match):
        return f'assets/{match[1]}?v={versions[match[1]]}'

    for folder in ("", "results/", "foundations/", *(p["path"] for p in PAPERS)):
        path = ROOT / folder / "index.html"
        html = path.read_text(encoding="utf-8")
        updated = re.sub(r'assets/(site\.css|pages\.css|site\.js|matrix-mark\.svg)(?:\?v=[\da-f]+)?(?=")',
                         versioned, html)
        if updated != html:
            write(path, updated)
    urls = ("", "results/", "foundations/", *(paper["path"] for paper in PAPERS))
    write("sitemap.xml", '<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
          + "".join(f"  <url><loc>{SITE + url}</loc></url>\n" for url in urls) + "</urlset>\n")


if __name__ == "__main__":
    main()
