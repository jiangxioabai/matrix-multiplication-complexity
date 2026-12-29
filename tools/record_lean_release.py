"""Record a verified Lean release in the website inputs and GitHub paper lists."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
REPO = "https://github.com/jiangxioabai/matrix-multiplication-complexity"


def read(path):
    return path.read_text(encoding="utf-8")


def write(path, text):
    if not path.exists() or read(path) != text:
        path.write_text(text, encoding="utf-8", newline="\n")


def check(value, message):
    if not value:
        raise ValueError(message)


def release_manifest(folder, tag):
    check(re.fullmatch(r"[\w.-]+", tag), "Use a release tag without path components")
    listed = json.loads(read(ROOT / "content/results.json"))["papers"]
    keys = [p["id"] for p in listed]
    check(set(folder.glob("*.zip")) == {folder / f"{k}-lean.zip" for k in keys},
          "Expected one verified ZIP per paper")
    receipts = {k: json.loads(read(folder / (k + ".json"))) for k in keys}
    source = receipts[keys[0]]["base"]
    check(re.fullmatch(r"[a-f0-9]{40}", source), "Invalid source revision")
    catalogue = json.loads(subprocess.check_output(
        ["git", "-C", str(ROOT), "show", f"{source}:formalization/papers.json"]))
    check(set(catalogue) == set(keys), "Release and index differ")
    entries = {}
    for key, r in receipts.items():
        proof = catalogue[key]
        grade = max(g["status"] for g in proof["goals"])
        archive = folder / f"{key}-lean.zip"
        check(r["release"] and r["id"] == key and r["archive"] == archive.name, key)
        check(r["base"] == source and r["grade"] == grade and grade in {"A", "B"}, key)
        check(hashlib.sha256(archive.read_bytes()).hexdigest() == r["sha256"], key)
        pdf = ROOT / "preprints" / key / "paper.pdf"
        check(hashlib.sha256(pdf.read_bytes()).hexdigest() == proof["sha256"], key)
        with ZipFile(archive) as z:
            check(z.testzip() is None and source in z.read("README.md").decode(), key)
            check(z.read("MatrixComplexityLean.lean").decode().strip() ==
                  "import MatrixComplexityLean." + proof["entry"], key)
        entries[key] = dict(grade=grade, entry=proof["entry"], note=proof["grade_note"],
                            sha256=r["sha256"], paper_sha256=proof["sha256"])
    return dict(tag=tag, source=source, papers=entries)


def update_readmes(manifest):
    tag = manifest["tag"]
    base = f"{REPO}/blob/{manifest['source']}/formalization"
    overview = ROOT / "README.md"
    text = read(overview)
    edits = {}
    for key, record in manifest["papers"].items():
        url = f"{REPO}/releases/download/{tag}/{key}-lean.zip"
        entry = f"{base}/MatrixComplexityLean/{record['entry']}.lean"
        links = (f"[Lean formalization (.zip)]({url}) · [Lean source]({entry}) · "
                 f"[Grade {record['grade']} coverage]({base}/coverage.md#{key})")
        paper = ROOT / "preprints" / key / "README.md"
        body = read(paper)
        start = f"<!-- lean:{key} -->"
        end = "<!-- /lean -->"
        # Regenerate only the marked parts, keeping any older source links intact.
        pattern = re.escape(start) + r".*?" + re.escape(end)
        block = f"{start}\n{links}\n\n{record['note']}\n{end}"
        if start in body:
            body, n = re.subn(pattern, lambda _: block, body, flags=re.S)
        else:
            body, n = re.subn(r"(?m)^\[Read the preprint \(PDF\)\].*$",
                              lambda m: m[0] + "\n\n" + block, body)
        check(n == 1, f"Ambiguous paper links for {key}")
        edits[paper] = body
        row = f"{start} · {links}{end}"
        if start in text:
            text, n = re.subn(pattern, lambda _: row, text, flags=re.S)
        else:
            text, n = re.subn(r"(?m)^.*\[PDF\]\(\./preprints/" + re.escape(key) + r"/paper\.pdf\).*$",
                              lambda m: m[0] + row, text)
        check(n == 1, f"Ambiguous index links for {key}")
    note = (f"Each paper has its own [Lean 4 archive]({REPO}/releases/tag/{tag}) with sources, "
            "a coverage table and the declaration audit.\n"
            "**Grade A** proofs use the paper’s stated assumptions. **Grade B** proofs also "
            "depend on named external results.\n"
            f"See the [theorem index]({base}/coverage.md) and [build instructions]({base}/README.md).")
    marker = "<!-- lean-release -->"
    summary = marker + "\n" + note + "\n<!-- /lean-release -->"
    if marker in text:
        text, n = re.subn(marker + r".*?<!-- /lean-release -->", lambda _: summary, text, flags=re.S)
    else:
        text, n = re.subn(r"(?m)^(## Lean formalization\n\n)[^\n]+(?:\n[^\n]+)*",
                          lambda m: m[1] + summary, text)
    check(n == 1, "Missing Lean overview")
    edits[overview] = text
    for page, body in edits.items():
        write(page, body)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundles", type=Path, required=True)
    parser.add_argument("--tag", required=True)
    args = parser.parse_args()
    manifest = release_manifest(args.bundles.resolve(), args.tag)
    update_readmes(manifest)
    write(ROOT / "content/lean-release.json", json.dumps(manifest, indent=2, ensure_ascii=False) + "\n")
