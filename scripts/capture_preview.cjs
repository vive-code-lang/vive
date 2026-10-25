const path = require('path');
const {chromium} = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
(async()=>{
  const browser=await chromium.launch({headless:true,...(process.env.CHROMIUM_PATH?{executablePath:process.env.CHROMIUM_PATH}:{})});
  const page=await browser.newPage({viewport:{width:1440,height:960},reducedMotion:'reduce'});
  for(const theme of ['light','dark']) {
    await page.goto(process.env.VIVE_DOCS_URL || process.env.VIVE_DOCS_URL || 'http://127.0.0.1:8787');
    await page.evaluate(t=>{localStorage.setItem('vive-theme',t);document.documentElement.dataset.theme=t},theme);
    await page.reload();await page.evaluate(()=>document.fonts.ready);
    await page.locator('#run-kernel').click();await page.waitForFunction(()=>document.querySelector('#kernel-output').textContent==='285');
    await page.evaluate(()=>scrollTo(0,0));
    await page.screenshot({path:path.resolve(__dirname,`../docs/vive/results/screenshots/atlas-preview${theme==='dark'?'-dark':''}.png`)});
  }
  await browser.close();console.log('Captured the live research overview in light and dark for visual review');
})().catch(e=>{console.error(e);process.exit(1)});
