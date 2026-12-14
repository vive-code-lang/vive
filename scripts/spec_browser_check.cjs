/* Reference-reader checks through real Chromium CDP; optional Firefox/WebKit probes. */
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const {execFileSync} = require('node:child_process');
const {pathToFileURL} = require('node:url');
const {launchBrowser, origin} = require('./browser.cjs');
const root = path.resolve(__dirname, '..');
const results = process.env.VIVE_SPEC_RESULTS || path.join(root, 'docs/spec/results');
const screenshots = path.join(process.env.VIVE_SPEC_RESULTS || path.join(root, 'docs/vive/results'), 'screenshots');
const routes = ['/surface/spec/SPEC.html', '/core/spec/SPEC.html'];

(async () => {
  const gitBase = execFileSync('git', ['rev-parse', 'HEAD'], {cwd: root, encoding: 'utf8'}).trim();
  fs.mkdirSync(screenshots, {recursive:true});
  const browser = await launchBrowser();
  const errors = [], matrix = [], origins = new Set();
  const context = await browser.newContext({viewport:{width:1440,height:1000}});
  const page = await context.newPage();
  page.on('pageerror', error => errors.push(error.message));
  page.on('response', response => {if(response.status() >= 400) errors.push(`${response.status()} ${response.url()}`);});
  const cdp = await context.newCDPSession(page);
  await cdp.send('DOM.enable'); await cdp.send('CSS.enable'); await cdp.send('Page.enable'); await cdp.send('Network.enable');
  cdp.on('Network.requestWillBeSent', event => {if(event.request.url.startsWith('http')) origins.add(new URL(event.request.url).origin);});
  async function ready() {
    await page.evaluate(async () => {await document.fonts.ready; await Promise.all([...document.images].map(image => image.decode())); await Promise.all(document.getAnimations().filter(animation=>Number.isFinite(animation.effect.getComputedTiming().iterations)).map(animation=>animation.finished.catch(()=>{})));});
  }
  try {
    await page.goto(origin + '/docs/surface/README.html'); await ready();
    await page.screenshot({path:path.join(screenshots,'spec-baseline-surface-context.png')});
    await page.goto(origin + routes[0]); await ready();
    const normal = await page.screenshot();
    await page.evaluate(() => {document.body.style.background='#cc2222';});
    const probe = await page.screenshot();
    assert(!normal.equals(probe), 'Screenshot sanity preflight failed');
    await page.reload(); await ready();
    for (const theme of ['light','dark']) for (const [viewport,width,height] of [['desktop',1440,1000],['tablet',768,1024],['mobile',375,812],['small-mobile',320,812]]) for (const route of routes) {
      await page.setViewportSize({width,height});
      await page.emulateMedia({colorScheme:theme,reducedMotion:'no-preference'});
      await page.evaluate(theme => localStorage.setItem('vive-theme',theme), theme);
      await page.goto(origin + route); await ready();
      const geometry = await page.evaluate(() => ({width:innerWidth,scrollWidth:document.documentElement.scrollWidth,h1:document.querySelector('h1')?.textContent,theme:document.documentElement.dataset.theme,
        fonts:document.fonts.check('18px SpecBody')&&document.fonts.check('40px SpecDisplay')&&document.fonts.check('14px SpecCode'),
        diagrams:document.querySelectorAll('svg.diagram').length,images:[...document.images].every(image=>image.complete&&image.naturalWidth>0),
        paused:[...document.querySelectorAll('[data-motion] img')].every(image=>image.src.endsWith('.png')),
        duplicateIds:[...document.querySelectorAll('[id]')].map(e=>e.id).filter((id,i,a)=>a.indexOf(id)!==i),
        controls:[...document.querySelectorAll('button:not([hidden])')].every(button=>{
          if(button.getBoundingClientRect().height>=44) return true;
          // Distant viewport coordinates can round a 44px box down on a long page.
          const x=scrollX, y=scrollY;
          button.scrollIntoView({block:'center'});
          const height=button.getBoundingClientRect().height;
          scrollTo(x,y);
          return height>=44;
        }),
        bodyColor:getComputedStyle(document.body).color,canvas:getComputedStyle(document.body).backgroundColor}));
      assert(geometry.scrollWidth<=width+1,JSON.stringify({route,viewport,theme,geometry}));
      assert.equal(await page.locator('h1').count(),1);
      assert.equal(geometry.theme,theme); assert(geometry.fonts&&geometry.images&&geometry.paused&&geometry.controls);
      assert(geometry.diagrams>=2); assert.deepEqual(geometry.duplicateIds,[]);
      if(width<=800) {
        assert.equal(await page.locator('#chapter-navigation').getAttribute('open'),null);
        await page.locator('#chapter-navigation summary').click(); assert(await page.locator('#chapter-search').isVisible());
        await page.locator('#chapter-navigation summary').click();
      }
      if(viewport==='desktop'||viewport==='small-mobile') {
        await cdp.send('Page.captureScreenshot',{format:'png'}).then(result=>fs.writeFileSync(path.join(screenshots,`spec-${route.includes('/core/')?'core':'surface'}-${viewport}-${theme}.png`),Buffer.from(result.data,'base64')));
      }
      matrix.push({route,viewport,theme,geometry});
    }
    await page.setViewportSize({width:1440,height:1000});await page.goto(origin+routes[0]);await ready();
    await page.keyboard.press('/');assert(await page.locator('#chapter-search').evaluate(e=>e===document.activeElement));
    await page.locator('#chapter-search').fill('VC-013');
    await page.keyboard.press('Tab'); await page.keyboard.press('Enter');
    assert.equal(await page.evaluate(() => document.querySelector(':target')?.id), 'vc-013');
    await page.locator('#chapter-search').fill('zzzznochapter');assert((await page.locator('#chapter-count').textContent()).includes('No chapters'));
    await page.keyboard.press('Escape');assert.equal(await page.locator('#chapter-search').inputValue(),'');
    await page.locator('#theme-toggle').click();assert.equal(await page.locator('html').getAttribute('data-theme'),'light');
    const motion = page.locator('[data-motion]');
    await motion.locator('button').click();assert((await motion.locator('img').getAttribute('src')).endsWith('.gif'));
    await motion.locator('button').click();assert((await motion.locator('img').getAttribute('src')).endsWith('.png'));
    await page.emulateMedia({reducedMotion:'reduce'});await motion.locator('button').click();
    assert((await motion.locator('img').getAttribute('src')).endsWith('.png'));
    assert((await page.locator('#reader-status').textContent()).includes('Reduced motion'));
    await context.grantPermissions(['clipboard-read','clipboard-write']);
    await page.locator('.copy-code').first().click();
    assert.equal(await page.evaluate(()=>navigator.clipboard.readText()),await page.locator('.code-frame pre').first().textContent());
    await page.getByRole('link', {name: 'Core rule VC-013', exact: true}).click();
    assert(page.url().endsWith('/core/spec/SPEC.html#vc-013'));
    await ready();
    await page.emulateMedia({media:'print'});assert.equal(await page.locator('.masthead').evaluate(e=>getComputedStyle(e).display),'none');
    assert.equal(await page.locator('th').first().evaluate(e=>getComputedStyle(e).backgroundColor),'rgb(243, 243, 237)');
    await page.emulateMedia({media:'screen',reducedMotion:'reduce'});
    const noJs = await browser.newContext({javaScriptEnabled:false,viewport:{width:375,height:812},colorScheme:'dark'});
    const plain = await noJs.newPage();
    for(const route of routes){await plain.goto(origin+route);assert.equal(await plain.locator('h1').count(),1);assert(await plain.locator('article').textContent());assert.equal(await plain.locator('button:visible').count(),0);}
    await noJs.close();
    const disk = await context.newPage();
    for(const layer of ['surface','core']){await disk.goto(pathToFileURL(path.join(root,layer,'spec/SPEC.html')).href);await disk.evaluate(()=>document.fonts.ready);assert.equal(await disk.locator('h1').count(),1);assert(await disk.locator('body').evaluate(e=>getComputedStyle(e).backgroundColor!=='rgba(0, 0, 0, 0)'));}
    await disk.close();
    assert.deepEqual(errors,[]);assert.deepEqual([...origins],[new URL(origin).origin]);
    const report={tool:'Chromium through Chrome DevTools Protocol and Playwright',version:browser.version(),matrix,errors,requestOrigins:[...origins],
      git_base:gitBase,
      reviewed_core_revision:JSON.parse(fs.readFileSync(path.join(root,'docs/spec/compatibility.json'),'utf8')).core_reviewed_commit,
      checks:['Real CDP DOM/CSS/Page/Network inspection and nonblank screenshot preflight','Both specs in both themes at four viewport widths','Local fonts/assets, static diagrams and no duplicate IDs','Chapter search, exact rule lookup with the keyboard, theme control and cross-layer rule navigation','Clipboard copy and explicit GIF play/pause','Reduced motion, print, no-JavaScript reading and file URLs'],
      limitation:'Selected browser/geometry checks, not a complete accessibility audit. Other engines recorded separately.'};
    fs.mkdirSync(results,{recursive:true});
    fs.writeFileSync(path.join(results,'browser.json'),JSON.stringify(report,null,2)+'\n');
    console.log(`Chromium CDP: ${matrix.length} spec theme/viewport cases plus reader, motion, offline and keyboard flows passed.`);
  } finally {await browser.close();}
})().catch(error=>{console.error(error.stack);process.exit(1);});
