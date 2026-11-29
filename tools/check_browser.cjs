const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const { chromium } = require(process.env.SITE_PLAYWRIGHT || "playwright");
const screenshotDir = process.env.SITE_SCREENSHOTS || path.join(require("node:os").tmpdir(), "matrix-site-review");
fs.mkdirSync(screenshotDir, { recursive: true });

(async () => {
const browser = await chromium.launch({channel: process.env.SITE_CHROME || "chrome", headless:true});
const root = process.env.SITE_URL || "http://127.0.0.1:8765/";
const paths = ["", "results/", "foundations/", ...require("../content/results.json").papers.map(p=>"preprints/"+p.id+"/")];
const errors = [];
for (const [name,width,height] of [["desktop",1440,1000],["tablet",820,1180],["mobile",390,844]]) {
  const page = await browser.newPage({ viewport:{ width,height } });
  page.on("pageerror", e => errors.push(e.message));
  page.on("response", r => { if (r.status() >= 400) errors.push(r.status()+" "+r.url()); });
  for (const path of paths) {
    await page.goto(root+path);
    await page.evaluate(() => document.fonts.ready);
    const title = await page.locator("h1").count();
    assert.equal(title,1,path);
    assert.equal(await page.locator(".katex-error").count(),0,path);
    assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth <= innerWidth + 1), "overflow "+path+" "+name);
    if (!path.startsWith("preprints/")) assert.ok(await page.locator(".katex").count()>0,path);
    await page.screenshot({path:screenshotDir+"/"+name+"-"+(path.replaceAll("/","-")||"home")+".png",fullPage:true});
  }
  if(name !== "tablet"){
    await page.goto(root);
    assert.match(await page.locator("#linear-cost").innerText(),/3,072/);
    assert.match(await page.locator("#softmax-cost").innerText(),/196,608/);
    await page.locator("#size-n").press("ArrowRight");
    assert.match(await page.locator("#softmax-cost").innerText(),/1,048,576/);
    assert.match(await page.locator("#linear-shape").innerText(),/16 × 1/);
    await page.locator("#size-a").press("End");
    assert.match(await page.locator("#softmax-cost").innerText(),/16,777,216/);
    assert.match(await page.locator("#linear-cost").innerText(),/131,072/);
    assert.match(await page.locator("#cache-first-caption").innerText(),/8 scores/);
    assert.match(await page.locator("#cache-second-caption").innerText(),/36 scores/);
    await page.locator("#cache-n").press("End");
    assert.match(await page.locator("#cache-first-caption").innerText(),/12 scores/);
    assert.match(await page.locator("#cache-second-caption").innerText(),/78 scores/);
    assert.equal(await page.locator("#score-family, #rect-n").count(),0);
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
    assert.equal(await page.locator("header nav a[href*=foundations]").count(),0);
    assert.ok(await page.locator("main a[href*=foundations]").count() >= 12);
    assert.equal(await page.locator(".result:visible").count(),12);
    await page.locator("[data-filter=theme]").selectOption("resources");
    assert.equal(await page.locator(".result:visible").count(),4);
    await page.locator("#result-search").fill("Two-level I/O");
    assert.equal(await page.locator(".result:visible").count(),1);
    await page.locator("#result-search").fill("absent-query");
    assert.equal(await page.locator("#no-results").isVisible(),true);
    await page.locator("#result-search").fill("");
    await page.locator("[data-filter=theme]").selectOption("");
    assert.equal(await page.locator(".result:visible").count(),12);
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
