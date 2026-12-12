"""Check all served HTML files for broken local resources and fragment links."""
from html.parser import HTMLParser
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
if errors:
    raise SystemExit("\n".join(errors))
print(f"Checked {count} local links and assets across {len(pages)} pages.")
