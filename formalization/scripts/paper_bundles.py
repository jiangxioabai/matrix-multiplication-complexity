"""Build and recheck a self-contained archive for each paper with Python 3.11+."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import cache
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

PROJECT = Path(__file__).resolve().parents[1]
ROOT = PROJECT.parent
LIB = "MatrixComplexityLean"
REPO = "https://github.com/jiangxioabai/matrix-multiplication-complexity"
URL = "https://jiangxioabai.github.io/matrix-multiplication-complexity/preprints"
CONFIG = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
ALLOW = {"Classical.choice", "Quot.sound", "propext"}
BLOCK = re.compile(r"\b(?:sorry|admit|sorryAx|axiom|unsafe|native_decide|implemented_by|extern|run_tac|run_meta)\b")
IMPORT = re.compile(r"^(?:public )?import\s+([\w.]+)\s*$")
TEXT = "utf-8"


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read(path):
    # Use the same normalization as git(). Universal newline translation
    # would also rewrite lone carriage returns inside existing comments.
    return path.read_bytes().decode(TEXT).replace("\r\n", "\n")


def put(path, text):
    path.write_text(text, encoding=TEXT, newline="\n")


def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args]).decode(TEXT).replace("\r\n", "\n")


@cache
def committed(head, rel):
    return git("show", f"{head}:{rel}")


def catalog():
    index = json.loads(read(PROJECT / "papers.json"))
    website = json.loads(read(ROOT / "content/results.json"))["papers"]
    ids = [paper["id"] for paper in website]
    need(len(index) == len(ids) and set(index) == set(ids), "Paper index differs from website")
    entries = {v["entry"] for v in index.values()}
    need(len(entries) == len(ids), "Duplicate entry module")
    for key, item in index.items():
        need(re.fullmatch(r"[a-z0-9-]+", key), key)
        doc = ROOT / "preprints" / key / "paper.pdf"
        need(sha(doc.read_bytes()) == item["sha256"], f"PDF changed for {key}")
        need(item["goals"], f"Empty coverage for {key}")
        need(item.get("grade_note"), f"Missing scope summary for {key}")
        refs = set(item.get("references", {}))
        need(refs == {dep for g in item["goals"] for dep in g["external"]},
             f"Unused or missing reference for {key}")
        need(refs == set(item.get("premises", {})), f"Missing premise definition for {key}")
        for dep, names in item.get("premises", {}).items():
            need(names and all(re.fullmatch(r"MatrixComplexity(?:\.[^\W\d][\w']*)+", n) for n in names),
                 f"Invalid declaration for {dep}")
        for g in item["goals"]:
            need(g["status"] in {"A", "B", "C"}, key)
            if g["status"] != "C":
                need(g["declarations"] and not g["gap"], f"Incomplete {key} {g['ref']}")
                need(bool(g["external"]) == (g["status"] == "B"), f"Dependency mismatch for {key}")
            else:
                need(g["gap"], f"Unspecified gap in {key}")
            for dep in g["external"]:
                need(dep in item.get("references", {}), f"Unknown reference {dep}")
            for name in g["declarations"]:
                need(re.fullmatch(r"MatrixComplexity(?:\.[^\W\d][\w']*)+", name), f"Invalid declaration name {name}")
    return index


def modules(entry):
    """Allow only local imports and the dependencies of the pinned Lake project."""
    result = {}
    visiting = set()

    def visit(stem):
        need(stem == entry or not stem.startswith("Results"), f"Cross-paper import {stem}")
        need(stem not in visiting, f"Cyclic import {stem}")
        if stem in result:
            return
        visiting.add(stem)
        path = PROJECT / LIB / (stem + ".lean")
        need(path.is_file() and not path.is_symlink(), f"Missing file {path.name}")
        source = read(path)
        for line in source.splitlines():
            stripped = line.strip()
            if re.match(r"^(?:(?:public|meta|private)\s+)*import\s", stripped):
                match = IMPORT.fullmatch(stripped.split("--", 1)[0].strip())
                need(match, f"Review import in {stem} {stripped}")
                name = match[1]
                if name.startswith(LIB + "."):
                    _, dep = name.split(".", 1)
                    need(dep.isidentifier(), f"Unexpected dependency {name}")
                    visit(dep)
                else:
                    need(name.partition(".")[0] in {"Mathlib", "Lean", "Std", "Batteries", "Init"},
                         f"Unexpected package {name}")
        need(not BLOCK.search(source), f"Review forbidden declaration or tactic in {stem}")
        visiting.remove(stem)
        result[stem] = source

    visit(entry)
    return result


def declarations(item):
    claims = [name for g in item["goals"] for name in g["declarations"]]
    inputs = [name for group in item.get("premises", {}).values() for name in group]
    return list(dict.fromkeys(claims + inputs))


def grade(item):
    return max(g["status"] for g in item["goals"])


def audit_script(item):
    names = declarations(item)
    need(names, "At least one declaration must be available to audit")
    checks = [f"#check {n}\n#print {n}\n#print axioms {n}\n" for n in names]
    return f"import {LIB}\n\n" + "\n".join(checks)


def table_cell(value):
    return value.replace("|", r"\|").replace("\n", " ")


def locate(name, sources):
    short = re.escape(name.split(".")[-1])
    pattern = re.compile(rf"(?m)^(?:@\[[^\n]*\]\s+)?(?:noncomputable )?(?:theorem|lemma|def|abbrev|structure) (?:[\w']+\.)*{short}(?=\s|\(|:|$)")
    found = [(k, m) for k, text in sources.items() for m in pattern.finditer(text)]
    need(found, f"Missing source for {name}")
    if len(found) > 1:
        def full_name(k, m):
            stack = []
            for cmd, arg in re.findall(
                    r"(?m)^(?:noncomputable )?(namespace|section|end)(?:[ \t]+([\w.']+))?[ \t]*$",
                    sources[k][:m.start()]):
                if cmd == "end":
                    if stack:
                        stack.pop()
                else:
                    stack.append(arg if cmd == "namespace" else "")
            return ".".join(s for s in stack + [m.group(0).split()[-1]] if s)
        qualified = [(k, m) for k, m in found if full_name(k, m) == name]
        if qualified:
            found = qualified
    if len(found) > 1:
        exact = [(k, m) for k, m in found if m.group(0).split()[-1] == name.split(".")[-1]
                 and m.group(0).split()[-2] in {"theorem", "lemma"}]
        if exact:
            found = exact
    need(len(found) == 1, f"Ambiguous source for {name}")
    k, m = found[0]
    no = sources[k][:m.start()].count("\n") + 1
    return f"[~{name}~](./{LIB}/{k}.lean#L{no})".replace("~", chr(96))


def coverage(key, item, sources, bundled=False):
    entry = item["entry"]
    path = "./" + LIB + "/" + entry + ".lean"
    link = f"[{entry}]({path})" if entry in sources else f"Planned module {entry}"
    proof = ("Build and axiom audit passed. See [verification.md](./verification.md)." if bundled
             else item.get("verification", "Independent build and audit pending."))
    out = [
        f"## {item['title']}", "",
        f"[Paper]({URL}/{key}/paper.pdf) · {link} · **{grade(item)}**", "",
        f"PDF SHA-256  ~{item['sha256']}~", "",
        item["assumptions"], "",
        "| PDF page | Result | Claim | Grade | Checked declarations | Additional premises | Remaining work |",
        "|---|---|---|---|---|---|---|",
    ]
    for g in item["goals"]:
        names = "<br>".join(locate(n, sources) for n in g["declarations"])
        cells = (str(g["page"]), g["ref"], g["claim"], g["status"], names or "Pending",
                 ", ".join(g["external"]) or "None listed", g["gap"] or "—")
        out.append("| " + " | ".join(table_cell(c) for c in cells) + " |")
    out.extend(["", proof, ""])
    if item.get("notes"):
        out.extend([item["notes"], ""])
    for name, ref in item.get("references", {}).items():
        links = ", ".join(locate(n, sources) for n in item["premises"][name])
        out.extend([f"- **{name}** · {links}", "", f"  {ref}", ""])
    return "\n".join(out).replace("~", chr(96))


def update_coverage(index):
    out = ["# Main results", "",
           "The PDF hashes and theorem numbers identify the statements being checked. "
           "Each paper takes the lowest grade among its main claims.", "",
           "- **A**. The argument is verified under the assumptions in the paper.",
           "- **B**. The argument also uses named independent results as explicit parameters.",
           "- **C**. At least one mathematical step or verification check is outstanding.", "",
           "Original hypotheses appear above each table. The additional premises column is reserved "
           "for unimported external results. [Earlier supporting lemmas](./supporting-results.md) "
           "are listed separately.", "",
           "| Paper | Grade | Main claims | Verified A or B |", "|---|---|---:|---:|"]
    for key, item in index.items():
        gs = item["goals"]
        count = sum(g["status"] != "C" for g in gs)
        out.append(f"| [{key}](#{key}) | {grade(item)} | {len(gs)} | {count} |")
    for key, item in index.items():
        sources = modules(item["entry"]) if declarations(item) else {}
        out.extend(["", f'<a id="{key}"></a>', "", coverage(key, item, sources)])
    put(PROJECT / "coverage.md", "\n".join(out).rstrip() + "\n")


def prepare(key, item, release=False):
    sources = modules(item["entry"])
    paths = list(CONFIG) + [f"{LIB}/{stem}.lean" for stem in sources]
    for loc in (ROOT, PROJECT):
        for file in ("LICENSE", "LICENSE.md", "LICENSE.txt", "NOTICE", "NOTICE.md"):
            if (loc / file).is_file():
                paths.append((loc / file).relative_to(ROOT).as_posix() if loc == ROOT else file)
    data = {}
    for rel in paths:
        source = PROJECT / rel if (PROJECT / rel).is_file() else ROOT / rel
        data[rel] = read(source).encode(TEXT)
    head = git("rev-parse", "HEAD").strip()
    digest = sha(b"".join(k.encode(TEXT) + b"\0" + data[k] for k in sorted(data)))
    if release:
        need(grade(item) != "C", "Incomplete paper")
        for rel in [*paths, "papers.json", "coverage.md", LIB + ".lean", "scripts/paper_bundles.py", "../content/results.json"]:
            path = PROJECT / rel if (PROJECT / rel).is_file() else ROOT / rel
            need(committed(head, path.resolve().relative_to(ROOT).as_posix()) == read(path),
                 f"Uncommitted source {rel}")
        pdf = f"preprints/{key}/paper.pdf"
        need(sha(subprocess.check_output(["git", "-C", str(ROOT), "show", f"{head}:{pdf}"])) == item["sha256"],
             f"Uncommitted PDF for {key}")
        version = f"[{head}]({REPO}/tree/{head}/formalization)"
    else:
        version = f"Local verification snapshot based on [{head}]({REPO}/tree/{head}/formalization)"
    need(f"import {LIB}.{item['entry']}" in read(PROJECT / (LIB + ".lean")).splitlines(),
         "Entry missing from default library")
    data[LIB + ".lean"] = f"import {LIB}.{item['entry']}\n".encode(TEXT)
    data["Audit.lean"] = audit_script(item).encode(TEXT)
    data["coverage.md"] = ("# Coverage\n\n" + coverage(key, item, sources, True)).encode(TEXT)
    manifest = json.loads(data["lake-manifest.json"])
    rev = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
    md = f"""# {item['title']}

[Paper PDF]({URL}/{key}/paper.pdf) · [Main statements](./coverage.md) · [Audit](./verification.md)

This bundle contains the complete local import closure of
[{item['entry']}](./{LIB}/{item['entry']}.lean).
Its coverage grade is **{grade(item)}**. {item['grade_note']}
See the table for hypotheses, extra premises and limitations.

## Reproduce

Install [Elan](https://github.com/leanprover/elan), Git and Python if needed for your system.
Run these commands in the extracted directory with access to the public dependency repositories.

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
~~~

The first command obtains prebuilt dependencies. It is optional with an existing pinned cache.
The second compiles every bundled proof. The last prints the indexed declarations, their
terms, any additional premise definitions and their axiom dependencies. Compare the output
with [audit.txt](./audit.txt).
Only propext, Classical.choice and Quot.sound are permitted as foundational axioms.
Any extra mathematical premises are explicit arguments, documented separately.

## Provenance

- Paper ID  ~{key}~
- PDF SHA-256  ~{item['sha256']}~
- Source  {version}
- Local sources and lockfiles digest  ~{digest}~
- Toolchain  ~{data['lean-toolchain'].decode(TEXT).strip()}~
- Mathlib  [{rev}](https://github.com/leanprover-community/mathlib4/tree/{rev})

Dependency versions are pinned in lake-manifest.json. Third-party sources and binaries
are obtained separately under their respective licenses.
"""
    data["README.md"] = md.replace("~", chr(96)).encode(TEXT)
    return data, head, digest


def archive(path, data):
    with ZipFile(path, "w", compression=ZIP_DEFLATED, compresslevel=9) as z:
        for name in sorted(data):
            info = ZipInfo(name)
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            info.compress_type = ZIP_DEFLATED
            z.writestr(info, data[name], compresslevel=9)
    with ZipFile(path) as z:
        need(z.testzip() is None and len(z.namelist()) == len(data), "Bad archive")
        for name in data:
            need(z.read(name) == data[name], f"File changed in archive {name}")


def attach_cache(path, cache):
    cache = cache.resolve()
    need(not cache.is_relative_to(ROOT), "The verification cache must be external")
    deps = json.loads(read(path / "lake-manifest.json"))["packages"]
    need({p.name for p in cache.iterdir() if p.is_dir()} == {p["name"] for p in deps},
         "Unexpected third-party cache layout")
    for dep in deps:
        folder = cache / dep["name"]
        need(not folder.resolve().is_relative_to(ROOT), "Dependency points to the project")
        head = subprocess.check_output(["git", "-C", str(folder), "rev-parse", "HEAD"], text=True)
        need(head.strip() == dep["rev"], f"Incorrect dependency revision {dep['name']}")
        subprocess.run(["git", "-C", str(folder), "diff", "--quiet", "HEAD"], check=True)
    (path / ".lake").mkdir()
    link = path / ".lake" / "packages"
    if os.name == "nt":
        cmd = "New-Item -ItemType Junction -Path $env:TARGET_LAKE -Target $env:PINNED_LAKE -ErrorAction Stop | Out-Null"
        subprocess.run(["powershell.exe", "-NoProfile", "-NonInteractive", "-Command", cmd],
                       env=dict(os.environ, TARGET_LAKE=str(link), PINNED_LAKE=str(cache)), check=True)
    else:
        link.symlink_to(cache, target_is_directory=True)
    need(link.resolve() == cache, "Cache link does not resolve to the expected location")


def parse_audit(output, item):
    clean = {}
    types = {}
    for n in declarations(item):
        check = rf"^{re.escape(n)}(?:\.\{{[^}}]*\}})?(?=\s)(.*?)\n(?:theorem |def |opaque |abbrev )"
        found = re.search(check, output, re.S | re.M)
        need(found, f"Missing printed type or term for {n}")
        types[n] = found[1]
        rule = rf"'{re.escape(n)}'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
        hits = list(re.finditer(rule, output))
        need(len(hits) == 1, f"Missing or ambiguous axiom report for {n}")
        axioms = sorted(x.strip() for x in (hits[0][1] or "").split(",") if x.strip())
        need(set(axioms) <= ALLOW, f"Unexpected axioms for {n} {axioms}")
        clean[n] = axioms
    # Cross-check the catalogue against occurrences in the types of each row.
    # This supplements human review of semantics, argument positions and definitions.
    premises = item.get("premises", {})
    names = {n for group in premises.values() for n in group}
    for goal in item["goals"]:
        declared = {n for key in goal["external"] for n in premises[key]}
        actual = {n for n in names if any(n in types[t] for t in goal["declarations"])}
        need(actual == declared, f"Premise mismatch for {goal['ref']} {actual ^ declared}")
    return clean


def run(command, path, logfile):
    print(" ", " ".join(command), flush=True)
    env = {k: v for k, v in os.environ.items()
           if k.upper() not in {"LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_PACKAGES_DIR",
                                "LAKE_HOME", "LEAN_GITHASH", "LEAN_OPTS"}}
    env.setdefault("LEAN_NUM_THREADS", "1")
    with logfile.open("wb") as log:
        rc = subprocess.run(command, cwd=path, stdin=subprocess.DEVNULL, stdout=log,
                            stderr=subprocess.STDOUT, env=env).returncode
    need(rc == 0, f"Command failed. Review {logfile}")
    return read(logfile)


def check_zip(zpath, item, work, cache, suffix):
    path = Path(tempfile.mkdtemp(prefix="lean-", dir=work))
    print(" Checking", zpath.name, "in", path, flush=True)
    need(not path.resolve().is_relative_to(ROOT), "Build directory belongs to the source checkout")
    with ZipFile(zpath) as z:
        for n in z.namelist():
            need((path / n).resolve().is_relative_to(path) and not n.startswith(".lake"), n)
        z.extractall(path)
    logbase = work / (zpath.stem + "-" + suffix)
    if cache:
        attach_cache(path, cache)
    else:
        run(["lake", "exe", "cache", "get"], path, logbase.with_suffix(".cache.log"))
    run(["lake", "build"], path, logbase.with_suffix(".build.log"))
    expected = {p.stem for p in (path / LIB).glob("*.lean")}
    built = {p.stem for p in (path / ".lake/build/lib/lean" / LIB).glob("*.olean")}
    need(built == expected, f"Unexpected build closure {built ^ expected}")
    audit = run(["lake", "env", "lean", "Audit.lean"], path, logbase.with_suffix(".audit.log"))
    need(str(ROOT).lower() not in audit.lower() and str(path).lower() not in audit.lower(),
         "Local paths in public audit")
    need(not re.search(r"(?i)[a-z]:[\\/]|/(?:Users|home|tmp)/", audit), "Absolute path in audit")
    need(not BLOCK.search(audit), "Forbidden constant in audit")
    with ZipFile(zpath) as z:
        for n in z.namelist():
            need(z.read(n) == (path / n).read_bytes(), f"Build changed {n}")
    report = parse_audit(audit, item)
    print(" ", len(built), "modules and", len(report), "declarations checked.", flush=True)
    return audit, report


def finish_data(data, audit, report):
    data["audit.txt"] = audit.encode(TEXT)
    nmods = sum(1 for p in data if p.startswith(LIB + "/"))
    lines = ["# Independent verification", "",
             "A fresh extraction was compiled with the pinned toolchain and public dependencies.",
             f"Lake built all {nmods} local modules and the root library. The build and audit each exited with code 0.",
             "The audit from the fresh build matches the transcript in this archive.",
             "", "The full output of the declaration audit is in [audit.txt](./audit.txt). "
             "Axiom checks cover proof terms. Explicit hypotheses and the scope of each result "
             "are documented in [coverage.md](./coverage.md).", "",
             "| Declaration | Foundational axioms |", "|---|---|"]
    for n, names in report.items():
        lines.append(f"| {n} | {', '.join(names) or 'None'} |")
    data["verification.md"] = ("\n".join(lines) + "\n").encode(TEXT)
    for n, body in data.items():
        need(not re.search(rb"(?i)\b[a-z]:[\\/]|/(?:Users|home|tmp)/", body), f"Local path in {n}")


def candidate(key, item, folder, data, digest):
    """Use a prior check to predict the audit. Each final ZIP still gets a fresh build."""
    if folder is None:
        return None
    receipt = folder / (key + ".json")
    if not receipt.is_file():
        receipt = folder / key / receipt.name
    if not receipt.is_file():
        return None
    old = json.loads(read(receipt))
    if old.get("source_digest") != digest:
        return None
    path = receipt.with_name(key + "-lean.zip")
    need(old["id"] == key and old["archive"] == path.name, "Mismatched prior receipt")
    need(sha(path.read_bytes()) == old["sha256"], f"Corrupt prior ZIP for {key}")
    with ZipFile(path) as z:
        expected = set(data) | {"audit.txt", "verification.md"}
        if set(z.namelist()) != expected or len(z.namelist()) != len(expected):
            return None
        for n, body in data.items():
            if n not in {"README.md", "coverage.md"} and z.read(n) != body:
                return None
        audit = z.read("audit.txt").decode(TEXT)
    report = parse_audit(audit, item)
    need(report == old["declarations"] and not BLOCK.search(audit), f"Inconsistent prior audit for {key}")
    return audit, report


def verify(key, item, out, work, cache, release, previous=None, resume=False, audit_dir=None):
    data, head, digest = prepare(key, item, release)
    target = out / f"{key}-lean.zip"
    receipt = out / (key + ".json")
    if resume and receipt.exists():
        info = json.loads(read(receipt))
        need(info["base"] == head and info["release"] == release and info["grade"] == grade(item),
             f"Different source commit, mode or grade for {key}")
        done = candidate(key, item, out, data, digest)
        need(done is not None, f"Stale receipt for {key}")
        finish_data(data, *done)
        with ZipFile(target) as z:
            need(all(z.read(n) == body for n, body in data.items()), f"Changed output for {key}")
        print(" Already verified", target.name, info["sha256"], flush=True)
        return info
    checked = candidate(key, item, previous, data, digest)
    # A project transcript is only a prediction. Release requires identical output
    # from a new extraction, including the proof terms and axiom dependencies.
    prediction = audit_dir / f"{key}.audit.txt" if audit_dir else None
    seeded = checked is None and prediction is not None and prediction.is_file()
    if seeded:
        raw = read(prediction)
        need(not BLOCK.search(raw), f"Forbidden constant in the supplied transcript for {key}")
        checked = raw, parse_audit(raw, item)
        print(" Using the local audit as a candidate for", key, flush=True)
    elif checked is None:
        first = work / f"{key}-candidate.zip"
        archive(first, data)
        checked = check_zip(first, item, work, cache, "initial")
    else:
        print(" Matched the previous compilation inputs for", key, flush=True)
    finish_data(data, *checked)
    final = work / target.name
    archive(final, data)
    audit, report = check_zip(final, item, work, cache, "final")
    if seeded and (audit, report) != checked:
        print(" Rebuilding with the fresh audit for", key, flush=True)
        finish_data(data, audit, report)
        archive(final, data)
        audit, report = check_zip(final, item, work, cache, "recheck")
    current, now, digest2 = prepare(key, catalog()[key], release)
    need((now, digest2) == (head, digest), "Source changed during verification")
    finish_data(current, audit, report)
    need(current == data, f"Non-reproducible audit, build record or sources for {key}")
    need(not target.exists() or target.read_bytes() == final.read_bytes(), "Use a new output folder")
    target.write_bytes(final.read_bytes())
    info = dict(id=key, grade=grade(item), archive=target.name, sha256=sha(target.read_bytes()),
                base=head, source_digest=digest, declarations=report, release=release)
    print(" Verified", target.name, info["sha256"], flush=True)
    put(receipt, json.dumps(info, indent=2, ensure_ascii=False) + "\n")
    return info


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--paper", action="append", default=[])
    ap.add_argument("--out", type=Path, help="Directory outside the project for verified archives")
    ap.add_argument("--work", type=Path, help="New extraction directories and verification logs")
    ap.add_argument("--cache", type=Path, help="External .lake/packages directory at the locked revisions")
    ap.add_argument("--coverage", action="store_true", help="Regenerate the main coverage page")
    ap.add_argument("--release", action="store_true", help="Require all goals at A or B and committed sources")
    ap.add_argument("--previous", type=Path, help="Prior verified bundles to seed the audit, still rebuilt from ZIP")
    ap.add_argument("--audit-dir", type=Path, help="Use <paper-id>.audit.txt as a prediction for the clean check")
    ap.add_argument("--resume", action="store_true", help="Continue a trusted, interrupted verification at the same commit")
    ap.add_argument("--jobs", type=int, default=1, help="Maximum independent projects to check in parallel")
    args = ap.parse_args()
    if args.jobs < 1:
        ap.error("--jobs must be positive")
    index = catalog()
    if args.coverage:
        update_coverage(index)
        if not args.out:
            return
    if not args.out or not args.work:
        ap.error("--out and --work are required for verification")
    out, work = args.out.resolve(), args.work.resolve()
    need(not out.is_relative_to(ROOT) and not work.is_relative_to(ROOT), "Use external output folders")
    need(out != work, "Keep verified and intermediate archives separate")
    for folder in (out, work):
        folder.mkdir(parents=True, exist_ok=True)
    if args.release:
        need(all(grade(item) in {"A", "B"} for item in index.values()), "Incomplete release")
        need(not args.paper, "A release covers every paper")
    items = args.paper or list(index)
    need(len(items) == len(set(items)) and set(items) <= set(index), "Unknown or duplicate paper")
    def execute(key):
        return verify(key, index[key], out, work, args.cache, args.release, args.previous, args.resume, args.audit_dir)

    if args.jobs == 1:
        receipts = [execute(k) for k in items]
    else:
        # Start the larger projects first. Keep the published manifest in index order.
        order = sorted(items, key=lambda k: -len(modules(index[k]["entry"])))
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            tasks = {k: pool.submit(execute, k) for k in order}
            receipts = [tasks[k].result() for k in items]
    need(len({r["base"] for r in receipts}) == 1, "Mixed source commits")
    if args.release:
        need({p.name for p in out.glob("*.zip")} == {r["archive"] for r in receipts},
             "Unexpected ZIP in the output directory")
    put(out / "SHA256SUMS", "".join(f"{r['sha256']}  {r['archive']}\n" for r in receipts))


if __name__ == "__main__":
    main()
