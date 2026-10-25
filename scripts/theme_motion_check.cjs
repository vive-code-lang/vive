const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const playwright=require(process.env.PLAYWRIGHT_MODULE||'playwright');
const root=path.resolve(__dirname,'..'),origin=process.env.VIVE_DOCS_URL||'http://127.0.0.1:8787';
const engine=process.env.BROWSER_ENGINE||'chromium',executablePath=process.env.BROWSER_PATH||process.env.CHROMIUM_PATH;
(async()=>{
 const browser=await playwright[engine].launch({headless:true,...(executablePath?{executablePath}:{})});
 const errors=[],matrix=[],dest=path.join(root,'docs/vive/results/screenshots');fs.mkdirSync(dest,{recursive:true});
 try{
  const page=await browser.newPage({viewport:{width:1440,height:960},reducedMotion:'no-preference'});
  page.on('pageerror',e=>errors.push(e.message));page.on('response',r=>{if(r.status()>=400)errors.push(r.status()+' '+r.url())});
  await page.goto(origin+'/brand/mascots/themes.html');
  await page.evaluate(async()=>{await document.fonts.ready;document.querySelectorAll('img').forEach(i=>i.loading='eager');await Promise.all([...document.images].map(i=>i.decode()));});
  for(const palette of ['clover','yuzu'])for(const scheme of ['light','dark']){await page.locator(`[data-preview-config="${palette}"][data-preview-scheme="${scheme}"]`).click();assert.equal(await page.locator('html').getAttribute('data-studio-theme'),scheme);}
  assert.equal(await page.locator('.mode-preview').count(),4);assert.equal(await page.locator('.motion-row').count(),4);assert.equal(await page.locator('.animation-catalog li').count(),18);
  assert.equal(await page.locator('body').getAttribute('data-motion'),'on');
  await page.locator('#motion-toggle').click();assert.equal(await page.locator('body').getAttribute('data-motion'),'off');
  assert.equal(await page.locator('.motion-stage img').first().evaluate(e=>getComputedStyle(e).animationPlayState),'paused');
  await page.locator('#motion-toggle').click();assert.equal(await page.locator('body').getAttribute('data-motion'),'on');
  for(const palette of ['clover','yuzu']){
   await page.locator(`[data-palette="${palette}"]`).click();assert.equal(await page.locator(`[data-palette="${palette}"]`).getAttribute('aria-pressed'),'true');
   await page.locator(`[data-copy-palette="${palette}"]`).click();await page.waitForFunction(()=>document.querySelector('#theme-copy-status').textContent.length>0);
   for(const theme of ['light','dark']){
    if(await page.locator('html').getAttribute('data-studio-theme')!==theme)await page.locator('#studio-theme').click();
    for(const [name,width,height] of [['desktop',1440,960],['laptop',1280,720],['tablet',768,1024],['mobile',375,812],['small-mobile',320,812]]){
     await page.setViewportSize({width,height});await page.evaluate(()=>scrollTo({top:0,behavior:'instant'}));
     const geometry=await page.evaluate(()=>({width:innerWidth,scroll:document.documentElement.scrollWidth,heroBottom:document.querySelector('.theme-hero').getBoundingClientRect().bottom}));
     assert(geometry.scroll<=width+1,JSON.stringify({palette,theme,name,geometry}));
     if(name==='laptop')assert(geometry.heroBottom>600&&geometry.heroBottom<=height,JSON.stringify(geometry));
     if(['desktop','mobile'].includes(name))await page.screenshot({path:path.join(dest,`theme-motion-${engine}-${palette}-${name}-${theme}.png`)});
     matrix.push({palette,theme,name,...geometry});
    }
   }
  }
  await page.emulateMedia({reducedMotion:'reduce'});await page.waitForFunction(()=>document.querySelector('#motion-toggle').disabled);
  assert.equal(await page.locator('.motion-stage img').first().evaluate(e=>getComputedStyle(e).animationName),'none');
  for(const extension of ['.gif','.webm','.svg']){
   const link=page.locator(`.motion-downloads a[href$="${extension}"]`).first();assert.equal(await link.count(),1);
   const downloadPromise=page.waitForEvent('download');await link.click();const download=await downloadPromise;assert.equal(await download.failure(),null);
  }
  const context=await browser.newContext({javaScriptEnabled:false});const staticPage=await context.newPage();await staticPage.goto(origin+'/brand/mascots/themes.html');assert.equal(await staticPage.locator('.mode-preview').count(),4);assert.equal(await staticPage.locator('.motion-row').count(),4);await context.close();
  assert.deepEqual(errors,[]);fs.writeFileSync(path.join(root,`docs/vive/results/theme-motion-${engine}.json`),JSON.stringify({engine,version:browser.version(),themeConfigurations:4,newVariants:4,animatedSvgConcepts:18,matrix,controls:'pause/play, palette choice, copy feedback, reduced motion and actual GIF/WebM/SVG downloads passed',errors},null,2)+'\n');
  console.log(`${engine}: four light/dark configurations, four new variants, 18 animated SVGs, actual motion controls/downloads and 20 theme/viewport cases passed`);
 }finally{await browser.close();}
})().catch(e=>{console.error(e);process.exit(1)});
