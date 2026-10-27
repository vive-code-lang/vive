/* Review the current three-style Yuzu page in a real browser. */
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const playwright = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
const root = path.resolve(__dirname, '..');
const origin = process.env.VIVE_DOCS_URL || 'http://127.0.0.1:8787';
const engine = process.env.BROWSER_ENGINE || 'chromium';
const executablePath = process.env.BROWSER_PATH || process.env.CHROMIUM_PATH;
const screenshots = path.join(root, 'docs/vive/results/screenshots');
fs.mkdirSync(screenshots, {recursive:true});
(async () => {
  const browser = await playwright[engine].launch({headless:true, ...(executablePath?{executablePath}:{})});
  const errors=[], matrix=[], origins=new Set();
  try {
    const page=await browser.newPage({viewport:{width:1440,height:960}, reducedMotion:'reduce'});
    page.on('pageerror',error=>errors.push(error.message));
    page.on('response',response=>{if(response.status()>=400)errors.push(`${response.status()} ${response.url()}`);});
    page.on('request',request=>origins.add(new URL(request.url()).origin));
    const route=origin+'/brand/mascots/yuzu.html';
    for(const scheme of ['light','dark']) for(const [name,width,height] of [['desktop',1440,960],['laptop',1280,720],['tablet',768,1024],['mobile',375,812],['small-mobile',320,812]]) {
      await page.setViewportSize({width,height});
      await page.goto(route);
      await page.evaluate(value=>localStorage.setItem('vive-theme',value),scheme);
      await page.reload();
      await page.evaluate(async()=>{await document.fonts.ready;await Promise.all([...document.images].map(image=>{image.loading='eager';return image.decode();}));});
      const geometry=await page.evaluate(()=>({width:innerWidth,scroll:document.documentElement.scrollWidth,scheme:document.documentElement.dataset.theme,background:getComputedStyle(document.body).backgroundColor}));
      assert(geometry.scroll<=width+1,JSON.stringify({name,scheme,geometry}));
      assert.equal(geometry.scheme,scheme);
      assert.equal(await page.locator('h1').count(),1);
      assert.equal(await page.locator('.yuzu-direction').count(),3);
      assert.equal(await page.locator('.yuzu-stage').count(),6);
      assert.equal(await page.locator('.yuzu-config li').count(),Object.keys(JSON.parse(fs.readFileSync(path.join(root,'assets/brand/theme.json'))).light).length*2);
      assert(await page.locator('#yuzu-motion').isDisabled());
      assert.equal(await page.locator('.yuzu-dancer').first().evaluate(image=>getComputedStyle(image).animationName),'none');
      if(name==='laptop')assert((await page.locator('.yuzu-hero').boundingBox()).height+104<=720,'Studio hero should fit a small laptop');
      matrix.push({name,scheme,...geometry});
      if(['desktop','small-mobile'].includes(name))await page.screenshot({path:path.join(screenshots,`yuzu-${engine}-${name}-${scheme}.png`),fullPage:true});
      if(name==='desktop')await page.screenshot({path:path.join(screenshots,`yuzu-${engine}-hero-${scheme}.png`)});
    }
    await page.emulateMedia({reducedMotion:'no-preference'});
    await page.goto(route);
    await page.locator('#yuzu-motion').click();
    assert.equal(await page.locator('#yuzu-motion').getAttribute('aria-pressed'),'true');
    await page.waitForFunction(()=>getComputedStyle(document.querySelector('.yuzu-dancer')).animationName==='yuzu-jive');
    await page.locator('#yuzu-motion').click();
    assert.equal(await page.locator('.yuzu-dancer').first().evaluate(image=>getComputedStyle(image).animationName),'none');
    await page.locator('#yuzu-theme').focus();await page.keyboard.press('Enter');
    const selected=await page.locator('html').getAttribute('data-theme');
    await page.reload();assert.equal(await page.locator('html').getAttribute('data-theme'),selected);
    await page.emulateMedia({reducedMotion:'reduce'});
    await page.waitForFunction(()=>document.querySelector('#yuzu-motion').disabled);
    const downloads=[];
    for(const selector of ['a[download][href$=".png"]','a[download][href$=".svg"]','a[download][href$=".gif"]','a[download][href$=".webm"]','a[download][href$=".json"]','a[download][href$=".css"]']) {
      const link=page.locator(selector).first();
      assert.equal(await link.count(),1,selector);
      const event=page.waitForEvent('download');await link.click();const download=await event;
      assert.equal(await download.failure(),null);downloads.push(download.suggestedFilename());
    }
    // Each SVG is self-contained and honors reduced motion independently of the page.
    for(const concept of JSON.parse(fs.readFileSync(path.join(root,'assets/brand/mascot/styles.json')))) {
      await page.goto(origin+`/assets/brand/generated/motion/${concept.id}.svg`);
      assert.equal(await page.locator('.character').evaluate(element=>getComputedStyle(element).animationName),'none');
    }
    const nojs=await browser.newContext({javaScriptEnabled:false,viewport:{width:375,height:812}});
    const staticPage=await nojs.newPage();await staticPage.goto(route);
    assert.equal(await staticPage.locator('.yuzu-direction').count(),3);
    assert.equal(await staticPage.locator('.yuzu-stage img').count(),6);
    assert.equal(await staticPage.locator('.yuzu-config li').count(),Object.keys(JSON.parse(fs.readFileSync(path.join(root,'assets/brand/theme.json'))).light).length*2);
    await nojs.close();
    assert.deepEqual(errors,[]);assert.deepEqual([...origins],[new URL(origin).origin]);
    const report={engine,version:browser.version(),matrix,downloads,checks:['3 distinct style directions; 6 light/dark art stages','All canonical semantic roles in both configurations','theme keyboard activation and persistence','play/pause and dynamic reduced-motion handling','3 independent animated SVG reduced-motion checks','all 6 download formats','art and configuration content without JavaScript','no script/network errors or external requests'],limitation:'Visual and interaction review; not a complete accessibility audit or articulated character animation'};
    fs.writeFileSync(path.join(root,`docs/vive/results/yuzu-studio-${engine}.json`),JSON.stringify(report,null,2)+'\n');
    console.log(`${engine}: ${matrix.length} theme/viewport cases, six formats, motion, no-JS and local-only checks passed`);
  } finally {await browser.close();}
})().catch(error=>{console.error(error);process.exit(1);});
