/* Inspect complete page styles, ambient controls and selected canvases in a real browser. */
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const playwright = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
const root = path.resolve(__dirname, '..');
const origin = process.env.VIVE_DOCS_URL || 'http://127.0.0.1:8787';
const engine = process.env.BROWSER_ENGINE || 'chromium';
const palette = JSON.parse(fs.readFileSync(path.join(root, 'assets/brand/theme.json')));
const rgb = hex => 'rgb(' + hex.slice(1).match(/../g).map(n => parseInt(n,16)).join(', ') + ')';
const retired = ['#193733','#142b26','#1b3c34','#fff5dd','#b4cfbe','#47665b','#216452','#426054','#24483e','#18372f'].map(rgb);
const routes = ['/', '/docs/12-results.html', '/surface/spec/SPEC.html', '/core/spec/SPEC.html', '/brand/', '/brand/mascots/yuzu.html', '/404.html'];

(async () => {
  const browser = await playwright[engine].launch({headless:true, executablePath:process.env.BROWSER_PATH || process.env.CHROMIUM_PATH});
  const errors = [], matrix = [], screenshots = path.join(root,'docs/vive/results/screenshots');
  fs.mkdirSync(screenshots,{recursive:true});
  try {
    const page = await browser.newPage({reducedMotion:'reduce'});
    page.on('pageerror',error=>errors.push(error.message));
    page.on('response',response=>{if(response.status()>=400)errors.push(`${response.status()} ${response.url()}`);});
    await page.goto(origin);
    for (const mode of ['light','dark']) for (const width of [320,768,1440]) for (const route of routes) {
      await page.setViewportSize({width,height:1000});
      await page.emulateMedia({colorScheme:mode});
      await page.evaluate(mode=>localStorage.setItem('vive-theme',mode),mode);
      await page.goto(origin+route);
      await page.evaluate(async()=>{await document.fonts.ready;document.querySelectorAll('img[loading=lazy]').forEach(image=>image.loading='eager');await Promise.all([...document.images].map(image=>image.decode()));});
      const state = await page.evaluate(retired=>{
        const rogue=[];
        for(const node of document.querySelectorAll('body *')) {
          const style=getComputedStyle(node);
          if(style.display==='none')continue;
          for(const property of ['color','backgroundColor','borderTopColor','fill','stroke']) {
            if(retired.includes(style[property]))rogue.push({tag:node.tagName,classes:String(node.className).slice(0,70),property,color:style[property]});
          }
        }
        return {canvas:getComputedStyle(document.body).backgroundColor,scrollWidth:document.documentElement.scrollWidth,scrollbar:getComputedStyle(document.documentElement).scrollbarColor,rogue};
      },retired);
      assert.equal(state.canvas,rgb(palette[mode].canvas),route);
      assert(state.scrollWidth<=width+1,JSON.stringify({route,width,state}));
      assert.deepEqual(state.rogue,[],`${route} ${mode}`);
      assert(state.scrollbar.includes(rgb(palette[mode].scrollbar)),state.scrollbar);
      assert(await page.locator('.background-motion').isDisabled());
      assert.equal(await page.locator('.ambient-groove i').first().evaluate(e=>getComputedStyle(e).animationName),'none');
      if(route==='/')assert.equal(await page.locator('.defra-lab').evaluate(e=>getComputedStyle(e).backgroundColor),rgb(palette[mode].surface));
      matrix.push({route,mode,width,canvas:state.canvas,scrollWidth:state.scrollWidth,retiredColors:state.rogue.length});
      if(width!==768){
        const name=route==='/'?'atlas':route.replaceAll('/','-').replace('.html','');
        await page.screenshot({path:path.join(screenshots,`theme-${engine}-${name}-${mode}-${width}.png`)});
        if(route==='/'&&width===1440)await page.locator('.defra-lab').screenshot({path:path.join(screenshots,`theme-${engine}-acceptance-${mode}.png`)});
      }
    }
    await page.setViewportSize({width:1440,height:1000});
    await page.emulateMedia({reducedMotion:'no-preference'});
    await page.evaluate(()=>localStorage.removeItem('vive-ambient'));
    await page.goto(origin+'/surface/spec/SPEC.html');
    const control=page.locator('.background-motion');
    assert.equal(await control.getAttribute('aria-pressed'),'true');
    const before=await page.locator('.ambient-groove i').first().evaluate(e=>getComputedStyle(e).transform);
    await page.waitForTimeout(180);
    const after=await page.locator('.ambient-groove i').first().evaluate(e=>getComputedStyle(e).transform);
    assert.notEqual(before,after,'Decorative trail should move when enabled');
    await control.focus();await page.keyboard.press('Enter');
    assert.equal(await control.getAttribute('aria-pressed'),'false');
    await page.reload();assert.equal(await control.getAttribute('aria-pressed'),'false');
    assert.equal(await page.locator('.hero-fruit').evaluate(e=>getComputedStyle(e).animationName),'none');
    await control.click();await page.emulateMedia({reducedMotion:'reduce'});
    await page.waitForFunction(()=>document.querySelector('.background-motion').disabled);
    assert(await control.isDisabled());assert.equal(await control.getAttribute('aria-pressed'),'false');
    await page.emulateMedia({forcedColors:'active'});
    assert.equal(await page.locator('.ambient-groove').evaluate(e=>getComputedStyle(e).display),'none');
    assert.deepEqual(errors,[]);
    const report={engine,version:browser.version(),palette:palette.name,matrix,checks:['Full DOM computed-style scan for retired palette on seven route families','Selected page and acceptance-panel backgrounds','Custom scrollbar palette','Keyboard pause, persisted state, actual transform motion, live reduced-motion change','Forced-colors background suppression','Local images load and viewport overflow'],errors,limitation:'Representative pages and known retired colors; not a complete WCAG or all-browser audit. Raster mascot details intentionally retain natural leaf colors.'};
    fs.writeFileSync(path.join(root,`docs/vive/results/theme-${engine}.json`),JSON.stringify(report,null,2)+'\n');
    console.log(`${engine}: ${matrix.length} complete-page theme cases and ambient-motion controls passed`);
  } finally {await browser.close();}
})().catch(error=>{console.error(error);process.exit(1);});
