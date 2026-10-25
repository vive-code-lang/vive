const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const playwright = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
const root = path.resolve(__dirname, '..');
const origin = process.env.VIVE_DOCS_URL || 'http://127.0.0.1:8787';
const engine = process.env.BROWSER_ENGINE || 'chromium';
const executablePath = process.env.BROWSER_PATH || process.env.CHROMIUM_PATH;
(async () => {
  const browser = await playwright[engine].launch({headless: true, ...(executablePath ? {executablePath} : {})});
  const errors = [], matrix = [], origins = new Set();
  const folder = path.join(root, 'docs/vive/results/screenshots');
  fs.mkdirSync(folder, {recursive: true});
  try {
    const page = await browser.newPage({viewport: {width:1440,height:960}, reducedMotion:'reduce'});
    page.on('pageerror', e => errors.push(e.message));
    page.on('response', r => {if(r.status() >= 400) errors.push(`${r.status()} ${r.url()}`);});
    page.on('request', r => origins.add(new URL(r.url()).origin));
    await page.goto(origin + '/brand/mascots/');
    await page.evaluate(async () => {await document.fonts.ready; document.querySelectorAll('img').forEach(img => img.loading='eager'); await Promise.all([...document.images].map(img => img.decode()));});
    const concepts = await page.locator('#concept-data').textContent().then(JSON.parse);
    assert.equal(concepts.length,14); assert.equal(await page.locator('.concept:visible').count(),14);
    for(const kind of ['fruit','animal']) {await page.locator(`[data-filter="${kind}"]`).click(); assert.equal(await page.locator('.concept:visible').count(),kind==='fruit'?4:10);}
    await page.locator('[data-filter="shortlist"]').click(); assert(await page.locator('#empty-shortlist').isVisible());
    await page.locator('[data-filter="all"]').click();
    await page.locator('[data-favorite="13-jive"]').click(); await page.reload();
    assert.equal(await page.locator('[data-favorite="13-jive"]').getAttribute('aria-pressed'),'true');
    await page.locator('[data-filter="shortlist"]').click(); assert.equal(await page.locator('.concept:visible').count(),1);
    await page.locator('[data-filter="all"]').click();
    for(const c of concepts) {
      await page.locator(`[data-id="${c.id}"] [data-preview]`).click();
      assert.equal(await page.locator('#active-name').textContent(),c.name);
      assert.equal(await page.locator('html').evaluate(e=>e.style.getPropertyValue('--concept-main')),c.primary);
      assert((await page.locator('#application-image').getAttribute('src')).endsWith(c.id+'.png'));
      await page.locator('#select-right').selectOption(c.id);
      assert((await page.locator('#compare-right h3').textContent()).startsWith(c.name));
    }
    await page.locator('[data-preview="01-nori"]').first().click();
    for(const theme of ['light','dark']) {
      if(await page.locator('html').getAttribute('data-studio-theme')!==theme) await page.locator('#studio-theme').click();
      for(const [label,width,height] of [['desktop',1440,960],['laptop',1280,720],['tablet',768,1024],['mobile',375,812],['small-mobile',320,812]]) {
        await page.setViewportSize({width,height}); await page.evaluate(()=>scrollTo(0,0));
        const geometry = await page.evaluate(()=>({width:innerWidth,scroll:document.documentElement.scrollWidth,heroBottom:document.querySelector('.studio-hero').getBoundingClientRect().bottom}));
        assert(geometry.scroll<=width+1,JSON.stringify({label,theme,geometry}));
        if(label==='laptop') assert(geometry.heroBottom<=height,JSON.stringify(geometry));
        if(['desktop','mobile'].includes(label)) await page.screenshot({path:path.join(folder,`mascot-${engine}-${label}-${theme}.png`)});
        matrix.push({label,theme,...geometry});
      }
    }
    await page.locator('#copy-shortlist').click();await page.waitForFunction(()=>document.querySelector('#copy-status').textContent.length>0);
    const response=await page.request.get(origin+'/assets/mascots/round-01/vive-mascot-concepts-round-01.zip');assert.equal(response.status(),200);assert((await response.body()).length>1000000);
    const staticContext=await browser.newContext({javaScriptEnabled:false});const staticPage=await staticContext.newPage();await staticPage.goto(origin+'/brand/mascots/');assert.equal(await staticPage.locator('.concept').count(),14);await staticContext.close();
    assert.deepEqual(errors,[]);assert.deepEqual([...origins],[new URL(origin).origin]);
    fs.writeFileSync(path.join(root,`docs/vive/results/mascot-${engine}.json`),JSON.stringify({engine,version:browser.version(),concepts:14,transparentOriginals:14,allPalettesAndCompare:'passed',favoritesPersistence:'passed',matrix,download:'passed',staticConcepts:'passed',errors},null,2)+'\n');
    console.log(`${engine}: 14 concepts/palettes, compare, saved shortlist, clipboard feedback, ZIP and 10 theme/viewport cases passed`);
  }finally{await browser.close();}
})().catch(e=>{console.error(e);process.exit(1)});
