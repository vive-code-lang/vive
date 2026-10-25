/* A compact embedded master keeps the self-contained SVG exports small. */
const fs=require('node:fs');
const path=require('node:path');
const {pathToFileURL}=require('node:url');
const {chromium}=require(process.env.PLAYWRIGHT_MODULE||'playwright');
const root=path.resolve(__dirname,'..');
(async()=>{
 const browser=await chromium.launch({headless:true,...(process.env.CHROMIUM_PATH?{executablePath:process.env.CHROMIUM_PATH}:{})});
 try {
  const page=await browser.newPage({viewport:{width:384,height:384},deviceScaleFactor:1});
  const file=path.join(root,'experiments/out/vive-brand/prepare.html');fs.mkdirSync(path.dirname(file),{recursive:true});fs.writeFileSync(file,'<!doctype html><title>Vive image export</title>');
  await page.goto(pathToFileURL(file).href);
  await page.setContent(`<style>html,body{margin:0;background:transparent}img{display:block;width:384px;height:384px}</style><img src="${pathToFileURL(path.join(root,'assets/brand/mascot/golden-swing.png')).href}" alt="Golden Swing">`);
  await page.evaluate(()=>document.querySelector('img').decode());
  await page.screenshot({path:path.join(root,'assets/brand/mascot/golden-swing-mark.png'),omitBackground:true});
 }finally{await browser.close();}
})().catch(error=>{console.error(error);process.exit(1);});
