# Research website maintenance

The site serves the checked-in HTML, CSS, JavaScript and assets directly from the root of the existing GitHub Pages branch. The .nojekyll marker and relative navigation support the repository’s current Pages subpath. Python is used for regeneration.

## Build and preview

From the repository root, use Python 3.10 or later.

    python tools/build_site.py
    python -m http.server 8765 --bind 127.0.0.1

Open [the local homepage](http://127.0.0.1:8765/). Results is at /results/. Its entries and the paper pages link to the relevant topics under /foundations/. The checked-in output requires no framework, package installation, credentials or third-party HTTP requests to render. KaTeX and the fonts are vendored with their licenses under assets/vendor/.

Commit the editable inputs and generated output together. Publishing from the existing GitHub Pages branch and root uses the current public URL.

## Add or revise a paper

1. Create or update the paper directory under preprints/. Include an abstract page, a PDF and a citation section. Use dates and publication status from a verified source.
2. Add an entry to content/results.json. Its id must match the paper directory. The builder reads its full title from the abstract page. Record the theorem locator, hypotheses, model, benchmark, proof ingredients, and any open question supported by the paper.
3. Reuse the theme and proof-tool keys. For a new proof tool, update the definitions and research uses in foundation_page() in tools/build_site.py.
4. Keep anonymous works separate from the attributed paper index. Keep exponents symbolic where numeric values depend on a cited result and record any conditional dependencies alongside the statement.
5. Regenerate the site. Update the GitHub README’s index, then preview the changed pages and compare each theorem summary with its PDF.

## Publish Lean downloads

See the [Lean build instructions](../formalization/README.md) for the pinned
toolchain, grading and independent archive checks. Use the verified output
directory with the ZIPs and JSON receipts. Create a new release at the proof
commit, upload the individual ZIPs to its draft, check all filenames and
checksums, and publish the release before updating the live links.

From the repository root, record the release tag and local bundle directory.
For example, the first release uses the following commands.

    python tools/record_lean_release.py --tag lean-v1.0.0 --bundles ../output/lean-release
    python tools/build_site.py
    python tools/check_links.py
    node --check assets/site.js

The recording script validates the publication list, proof commit, grade,
PDF hash, archive hash and entry module. It updates the GitHub README files
and content/lean-release.json. The site builder uses the recorded revision
for source and coverage links. It regenerates the download links on the
overview, Results and each corresponding paper page. A grade applies to
the main claims in the recorded PDF version. The notes identify conditions
and external premises. Preserve the older supporting-lemma links separately.

After deployment, check each public ZIP against its SHA-256 digest in
content/lean-release.json and confirm that the paper page links to the
corresponding archive. The offline checks verify link targets and PDF
versions. The browser tests also check the grouping of links and the grade.

## Verification

Run the local-link checker after regenerating the site.

    python tools/check_links.py
    node --check assets/site.js

For browser regression checks, install Playwright in a tooling environment with Chrome available, start the preview server and run:

    node tools/check_browser.cjs

Optional environment variables select the Playwright module path (SITE_PLAYWRIGHT), Chromium channel (SITE_CHROME), preview URL (SITE_URL), and screenshot directory (SITE_SCREENSHOTS). Site pages do not depend on Playwright. The browser check visits the overview, results, foundations, and all 14 abstract pages at three viewport sizes. It also exercises the four demonstrations, search, and the research-theme filter.

## Source layout

- content/home.html holds the homepage narrative and controls.
- content/rectangular.html and content/score-differences.html hold the demonstrations on Results and Mathematical Foundations.
- content/results.json holds structured results and classification.
- content/lean-release.json records per-paper Lean grades, hashes and the pinned source revision.
- tools/record_lean_release.py validates release receipts and synchronizes README links.
- tools/build_site.py holds the shared HTML, contraction figure, landscape relationships, and foundations prose.
- assets/site.css and assets/site.js implement the shared design and interactive demonstrations.
- preprints/ holds the individual paper pages and existing resources.
