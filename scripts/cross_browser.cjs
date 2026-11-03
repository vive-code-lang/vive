const fs = require('fs');
const path = require('path');
const assert = require('node:assert/strict');
const {launchBrowser, origin} = require('./browser.cjs');
const root = path.resolve(__dirname,'..');
(async () => {
  const reports = [];
  for (const engine of ['firefox', 'webkit']) {
    let browser;
    try {
      browser = await launchBrowser(engine);
      const page = await browser.newPage({viewport:{width:390,height:844},reducedMotion:'reduce',colorScheme:'dark'});
      const errors = [];page.on('pageerror',e=>errors.push(e.message));
      await page.goto(origin);await page.evaluate(()=>document.fonts.ready);
      await page.locator('#run-kernel').click();await page.waitForFunction(()=>document.querySelector('#kernel-output').textContent==='285');
      await page.locator('#search').fill('ownership');await page.locator('#search-results a').first().waitFor();
      await page.keyboard.press('Escape');
      await page.screenshot({path:path.join(root,`docs/vive/results/screenshots/home-${engine}.png`),fullPage:true});
      await page.goto(origin+'/docs/06-language-specification.html');
      await page.locator('.menu-toggle').click();assert(await page.locator('#navigation').isVisible());await page.keyboard.press('Escape');
      const geometry=await page.evaluate(()=>({width:innerWidth,scroll:document.documentElement.scrollWidth,headerBottom:document.querySelector('header').getBoundingClientRect().bottom}));
      assert(geometry.scroll<=geometry.width+1,JSON.stringify(geometry));assert.deepEqual(errors,[]);
      reports.push({engine,status:'passed',geometry,scope:'390px dark mobile; real Wasm, search, docs menu and overflow'});
    } catch(error) { reports.push({engine,status:'unrun-or-failed',reason:String(error)}); }
    finally {if(browser)await browser.close();}
  }
  fs.writeFileSync(path.join(root,'docs/vive/results/cross-browser.json'),JSON.stringify(reports,null,2)+'\n');
  console.log(JSON.stringify(reports,null,2));
})().catch(error=>{console.error(error);process.exit(1)});
