"""Check all served HTML files for broken local resources and fragment links."""
import hashlib
from html.parser import HTMLParser
import json
import re
from pathlib import Path
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]


class Links(HTMLParser):
    def __init__(self, source):
        super().__init__(convert_charrefs=True)
        self.ids = set()
        self.links = []
        self.feed(source)

    def handle_starttag(self, tag, attrs):
        for key, value in attrs:
            if not value:
                continue
            if key == "id":
                self.ids.add(value)
            if key in {"href", "src"}:
                self.links.append(value)


pages = [ROOT / "index.html"]
for section in ("results", "foundations", "preprints"):
    pages.extend(sorted((ROOT / section).rglob("*.html")))
parsed = {page: Links(page.read_text(encoding="utf-8")) for page in pages}
errors = []
count = 0
for page, links in parsed.items():
    for link in links.links:
        address = urlsplit(link)
        if address.scheme or address.netloc:
            continue
        path = (page.parent / unquote(address.path)).resolve() if address.path else page
        if path.is_dir():
            path /= "index.html"
        fragment = unquote(address.fragment)
        count += 1
        if not path.is_file() or fragment and path in parsed and fragment not in parsed[path].ids:
            errors.append(f"{page.relative_to(ROOT)}: {link}")
release = json.loads((ROOT / "content/lean-release.json").read_text(encoding="utf-8"))
repo = "https://github.com/jiangxioabai/matrix-multiplication-complexity"
base = f"{repo}/releases/download/{release['tag']}"
proofs = f"{repo}/blob/{release['source']}/formalization"
archives = release["papers"]
if not re.fullmatch(r"[a-f0-9]{40}", release["source"]):
    errors.append("Invalid Lean source commit")
index = (ROOT / "README.md").read_text(encoding="utf-8")
for key, meta in archives.items():
    paper = ROOT / "preprints" / key
    download = f"{base}/{key}-lean.zip"
    coverage = f"{proofs}/coverage.md#{key}"
    source = f"{proofs}/MatrixComplexityLean/{meta['entry']}.lean"
    if not re.fullmatch(r"[a-f0-9]{64}", meta["sha256"]):
        errors.append(f"Invalid archive SHA-256 for {key}")
    if hashlib.sha256((paper / "paper.pdf").read_bytes()).hexdigest() != meta["paper_sha256"]:
        errors.append(f"Paper changed since Lean verification for {key}")
    for page in (ROOT / "index.html", ROOT / "results/index.html", paper / "index.html"):
        for target in (download, coverage, source + "#L1"):
            if parsed[page].links.count(target) != 1:
                errors.append(f"Expected one {target} in {page.relative_to(ROOT)}")
    for body in (index, (paper / "README.md").read_text(encoding="utf-8")):
        for target in (download, coverage, source):
            if body.count(f"]({target})") != 1:
                errors.append(f"Missing or duplicate README link for {key} at {target}")
for page, links in parsed.items():
    for url in links.links:
        if not url.startswith(f"{repo}/releases/download/") or not url.endswith("-lean.zip"):
            continue
        key = url.split("/")[-1].removesuffix("-lean.zip")
        if key not in archives or url != f"{base}/{key}-lean.zip":
            errors.append(f"Unknown or stale archive link at {page.relative_to(ROOT)}")
        elif "preprints" in page.relative_to(ROOT).parts and page.parent.name != key:
            errors.append(f"Wrong archive for {page.relative_to(ROOT)}")

if errors:
    raise SystemExit("\n".join(errors))
print(f"Checked {count} local links and assets across {len(pages)} pages.")
print(f"Checked the Lean source, coverage and download links for {len(archives)} papers.")
