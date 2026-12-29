const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const { chromium } = require(process.env.SITE_PLAYWRIGHT || "playwright");
const screenshotDir = process.env.SITE_SCREENSHOTS || path.join(require("node:os").tmpdir(), "matrix-site-review");
fs.mkdirSync(screenshotDir, { recursive: true });

(async () => {
const browser = await chromium.launch({channel: process.env.SITE_CHROME || "chrome", headless:true});
const root = process.env.SITE_URL || "http://127.0.0.1:8765/";
const papers = require("../content/results.json").papers;
const leanRelease = require("../content/lean-release.json");
const formalizations = leanRelease.papers;
const downloads = new Map(Object.keys(formalizations).map(id => [
  id, "https://github.com/jiangxioabai/matrix-multiplication-complexity/releases/download/" +
    leanRelease.tag + "/" + id + "-lean.zip"
]));
const paperPaths = papers.map(p => `preprints/${p.id}/`);
const leanLinks = new Map(paperPaths.map(paperPath => {
  const html = fs.readFileSync(path.join(__dirname, "..", paperPath, "index.html"), "utf8");
  const links = [...html.matchAll(/<a class="lean-link" href="([^"]+)">/g)].map(match => match[1]);
  return [paperPath, links];
}));
const paths = ["", "results/", "foundations/", ...paperPaths];
const errors = [];
for (const [name,width,height] of [["desktop",1440,1000],["tablet",820,1180],["mobile",390,844]]) {
  const page = await browser.newPage({ viewport:{ width,height } });
  page.on("pageerror", e => errors.push(e.message));
  page.on("response", r => { if (r.status() >= 400) errors.push(r.status()+" "+r.url()); });
  for (const path of paths) {
    await page.goto(root+path);
    await page.evaluate(() => document.fonts.ready);
    if (!path || path === "results/" || path.startsWith("preprints/")) {
      const selected = [...downloads.keys()].filter(id => !path.startsWith("preprints/") || path === "preprints/"+id+"/");
      const files = page.locator("a.lean-download");
      assert.equal(await files.count(), selected.length, path);
      for (const id of selected) {
        const file = page.locator('a.lean-download[href="'+downloads.get(id)+'"]');
        assert.equal(await file.innerText(), "Lean formalization (.zip)", id);
        assert.ok(await file.isVisible(), id);
        const group = file.locator("..");
        const grade = formalizations[id].grade;
        assert.equal(await group.locator(".lean-grade").innerText(), "Grade "+grade, id);
        assert.ok((await group.locator(".lean-grade").getAttribute("href")).endsWith("/coverage.md#"+id));
        assert.ok((await group.locator(".lean-link").getAttribute("href")).endsWith("/"+formalizations[id].entry+".lean#L1"));
        if (path === "results/") assert.equal(await file.locator("xpath=ancestor::article").getAttribute("id"), id);
        if (!path) assert.equal(await file.locator("xpath=ancestor::li/a[1]").getAttribute("href"), "preprints/"+id+"/");
      }
      const links = await page.locator("a.lean-link").evaluateAll(elements => elements.map(link => link.href));
      const expected = leanLinks.get(path) ?? [...leanLinks.values()].flat();
      assert.deepEqual(links.sort(), [...expected].sort(), path);
      for (const link of links) {
        assert.match(link, /\/formalization\/MatrixComplexityLean\/\w+\.lean#L\d+$/);
      }
    }
    if (path === "results/") {
      for (const paper of papers) {
        const statement = page.locator("#" + paper.id + " .statement p:last-child");
        const source = await statement.evaluate(element => {
          const copy = element.cloneNode(true);
          for (const math of copy.querySelectorAll(".katex")) {
            math.replaceWith("$" + math.querySelector("annotation").textContent + "$");
          }
          return copy.textContent;
        });
        assert.equal(source, paper.theorem, paper.id);
      }
    }
    const title = await page.locator("h1").count();
    assert.equal(title,1,path);
    assert.equal(await page.locator(".katex-error").count(),0,path);
    assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth <= innerWidth + 1), "overflow "+path+" "+name);
    if (!path.startsWith("preprints/")) assert.ok(await page.locator(".katex").count()>0,path);
    await page.screenshot({path:screenshotDir+"/"+name+"-"+(path.replaceAll("/","-")||"home")+".png",fullPage:true});
  }
  if(name !== "tablet"){
    await page.goto(root);
    const product = page.locator("#product");
    const original = await product.evaluate(canvas => canvas.toDataURL());
    await page.locator("#next-entry").click();
    assert.ok(await product.evaluate(canvas => canvas.toDataURL()) !== original);
    assert.equal(await page.locator(".study-grid a").count(),4);
    assert.equal(await page.locator("#poly-exp").innerText(),"1.563");
    await page.locator("#growth-width").press("End");
    assert.deepEqual(await page.locator(".curve-key output").allTextContents(),["3.000","2.250","2.250"]);
    await page.locator("#growth-width").press("Home");
    assert.deepEqual(await page.locator(".curve-key output").allTextContents(),["2.000","2.000","1.000"]);
    await page.locator('.study-grid a[href="#tensor-rank"]').click();
    await page.locator("#tensor-rank").waitFor();
    for (const term of ["first","second","both"]) {
      await page.locator('[data-term="'+term+'"]').click();
      const rank = term === "both" ? 2 : 1;
      assert.equal(await page.locator("#rank-value").innerText(),"Rank " + rank);
      assert.equal(await page.locator("#slices .filled").count(),rank);
    }
    await page.locator('.study-grid a[href="#contraction"]').click();
    await page.locator("#contraction").waitFor();
    assert.equal(await page.locator("#linear-cost").isVisible(),false);
    assert.match(await page.locator("#chain-output").innerText(),/128 × 1/);
    assert.equal(await page.locator("#entry-ratio").innerText(),"1,365.3×");
    await page.getByText("Show direct multiplication counts",{exact:true}).click();
    assert.equal(await page.locator("#linear-cost").isVisible(),true);
    assert.match(await page.locator("#linear-cost").innerText(),/3,072/);
    assert.match(await page.locator("#softmax-cost").innerText(),/196,608/);
    await page.locator("#size-n").press("ArrowRight");
    assert.match(await page.locator("#softmax-cost").innerText(),/786,432/);
    assert.match(await page.locator("#linear-shape").innerText(),/12 × 1/);
    assert.match(await page.locator("#chain-output").innerText(),/256 × 1/);
    await page.locator("#size-d").press("End");
    assert.match(await page.locator("#softmax-cost").innerText(),/16,777,216/);
    assert.match(await page.locator("#linear-cost").innerText(),/131,072/);
    await page.locator("#size-n").press("Home");
    assert.equal(await page.locator("#size-d").inputValue(),"8");
    assert.equal(await page.locator("#entry-ratio").innerText(),"8×");
    assert.match(await page.locator("#linear-shape").innerText(),/8 × 1/);
    await page.getByText("Show direct multiplication counts",{exact:true}).click();
    assert.equal(await page.locator("#linear-cost").isVisible(),false);
    await page.locator('.study-grid a[href="#cache-experiment"]').click();
    await page.locator("#cache-experiment").waitFor();
    assert.match(await page.locator("#cache-first-caption").innerText(),/8 of 36 scores/);
    assert.match(await page.locator("#cache-second-caption").innerText(),/36 of 36 scores/);
    assert.deepEqual(await page.locator(".cache-axis").allTextContents(),["Key","Query","Key","Query"]);
    assert.equal(await page.locator(".edit-marker").count(),2);
    await page.locator("#cache-edit").press("End");
    assert.match(await page.locator("#cache-second-caption").innerText(),/8 of 36/);
    await page.locator("#cache-edit").press("ArrowLeft");
    assert.equal(await page.locator('#cache-first-diagram rect.affected').count(),8);
    assert.equal(await page.locator('#cache-second-diagram rect.affected').count(),15);
    await page.locator("#cache-edit").press("Home");
    await page.locator("#cache-n").press("End");
    assert.match(await page.locator("#cache-first-caption").innerText(),/12 of 78 scores/);
    assert.match(await page.locator("#cache-second-caption").innerText(),/78 of 78 scores/);
    assert.equal(await page.locator("#score-family, #rect-n").count(),0);
    await page.locator('.study-grid a[href="#contraction"]').click();
    await page.locator("#contraction").waitFor();
    await page.getByRole("link",{name:"Explore score differences"}).click();
    assert.match(page.url(),/foundations\/#score-differences$/);
    const before = await page.locator(".prob-row span:last-child").allTextContents();
    await page.locator("#score-shift").press("End");
    assert.deepEqual(await page.locator(".prob-row span:last-child").allTextContents(),before);
    await page.locator("#score-family").selectOption("root");
    assert.match(await page.locator("#score-proof").innerText(),/Two exp/);
    await page.locator("#score-family").selectOption("double");
    assert.match(await page.locator("#score-proof").innerText(),/square/);
    await page.locator("#score-x").press("Home");
    assert.match(await page.locator("#score-x-out").innerText(),/-3.00/);
    await page.goto(root+"results/#rectangular");
    await page.locator("#rect-a").press("End");
    await page.locator("#rect-n").press("ArrowRight");
    assert.match(await page.locator("#rect-input").innerText(),/512 × 512/);
    await page.goto(root+"results/");
    assert.equal(await page.locator("h1").innerText(),"Results");
    assert.equal(await page.locator("#filters select").count(),1);
    assert.equal(await page.locator("header nav a[href*=foundations]").count(),1);
    assert.ok(await page.locator("main a[href*=foundations]").count() >= 12);
    assert.equal(await page.locator(".result:visible").count(),papers.length);
    await page.locator("[data-filter=theme]").selectOption("resources");
    assert.equal(await page.locator(".result:visible").count(),4);
    await page.locator("#result-search").fill("Two-level I/O");
    assert.equal(await page.locator(".result:visible").count(),1);
    await page.locator("#result-search").fill("absent-query");
    assert.equal(await page.locator("#no-results").isVisible(),true);
    await page.locator("#result-search").fill("");
    await page.locator("[data-filter=theme]").selectOption("");
    assert.equal(await page.locator(".result:visible").count(),papers.length);
    await page.locator("#result-search").fill("ridge");
    assert.equal(await page.locator(".result:visible").count(),1);
    await page.goto(root+"preprints/exact-ridge-prediction/");
    assert.equal(await page.locator("header nav a[href*=foundations]").count(),0);
    await page.getByRole("link",{name:"Mathematical Foundations"}).click();
    assert.match(page.url(),/foundations\/#.+$/);
  }
  await page.close();
  console.log(name+": "+paths.length+" pages, equations and viewport checked");
}
assert.deepEqual(errors,[]);
await browser.close();
})().catch(error=>{console.error(error);process.exit(1);});
