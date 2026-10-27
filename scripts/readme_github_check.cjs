/* Review the pushed README on GitHub itself through Chrome DevTools Protocol. */
const fs=require('node:fs');
const path=require('node:path');
const assert=require('node:assert/strict');
const {execFileSync}=require('node:child_process');
const {chromium}=require(process.env.PLAYWRIGHT_MODULE||'playwright');
const root=path.resolve(__dirname,'..');
(async()=>{
 const commit=execFileSync('git',['rev-parse','HEAD'],{cwd:root,encoding:'utf8'}).trim();
 const url=`https://github.com/vive-code-lang/vive/blob/${commit}/README.md`;
 const browser=await chromium.launch({headless:true,...(process.env.CHROMIUM_PATH?{executablePath:process.env.CHROMIUM_PATH}:{})});
 const report={tool:'Chrome DevTools Protocol',version:browser.version(),commit,url,cases:[],status:'unverified'};
 try{
  const page=await browser.newPage({viewport:{width:1440,height:1000}});
  const devtools=await page.context().newCDPSession(page);
  for(const domain of ['DOM','CSS','Page'])await devtools.send(domain+'.enable');
  for(const scheme of ['light','dark'])for(const motion of ['no-preference','reduce']){
   await page.emulateMedia({colorScheme:scheme,reducedMotion:motion});
   const response=await page.goto(url,{waitUntil:'domcontentloaded',timeout:45000});
   if(response.status()>=400)throw Error('GitHub document returned HTTP '+response.status());
   const article=page.locator('article.markdown-body').first();await article.waitFor({timeout:20000});
   await article.locator('img').evaluateAll(images=>Promise.all(images.map(image=>image.decode())));
   const state=await article.evaluate(element=>({text:element.innerText,images:[...element.querySelectorAll('img')].map(image=>({src:image.currentSrc,fallback:image.src,width:image.naturalWidth,height:image.naturalHeight})),sourceMedia:[...element.querySelectorAll('source')].map(source=>({media:source.media,matches:matchMedia(source.media).matches,srcset:source.srcset}))}));
   assert.equal(state.images.length,2);assert.equal(state.images[0].width,1600);assert.equal(state.images[0].height,600);
   assert.equal(state.images[1].width,640);assert.equal(state.images[1].height,220);
   assert.equal(state.sourceMedia.length,3,'GitHub must retain all theme/reduced-motion picture sources');
   const firstMatch=state.sourceMedia.find(source=>source.matches);
   const expected=firstMatch?new URL(firstMatch.srcset.trim().split(/\s+/)[0],url).href:state.images[0].fallback;
   assert.equal(state.images[0].src,expected);
   assert(!/\bi64\b|DefraDB|The Vive identity|syntax is a control|Clover|Nori/.test(state.text));
   const {root:document}=await devtools.send('DOM.getDocument',{depth:0});
   const {nodeId}=await devtools.send('DOM.querySelector',{nodeId:document.nodeId,selector:'article.markdown-body'});
   const styles=await devtools.send('CSS.getComputedStyleForNode',{nodeId});
   report.cases.push({scheme,motion,...state,computed:styles.computedStyle.filter(row=>['color','font-size','line-height'].includes(row.name))});
   if(motion==='reduce'){
    const box=await article.boundingBox();
    const screenshot=await devtools.send('Page.captureScreenshot',{format:'png',captureBeyondViewport:true,clip:{x:box.x,y:box.y,width:box.width,height:box.height,scale:1}});
    const destination=path.join(root,`docs/vive/results/screenshots/readme-github-${scheme}.png`);fs.mkdirSync(path.dirname(destination),{recursive:true});fs.writeFileSync(destination,Buffer.from(screenshot.data,'base64'));
   }
  }
  report.status='passed';console.log('Live GitHub: Golden Swing README, four theme/motion cases and Chrome DevTools inspection passed');
 }catch(error){report.status='unverified';report.reason=error.message;console.error('Live GitHub review could not complete: '+error.message);process.exitCode=1;}
 finally{fs.writeFileSync(path.join(root,'docs/vive/results/readme-github-devtools.json'),JSON.stringify(report,null,2)+'\n');await browser.close();}
})().catch(error=>{console.error(error);process.exit(1);});
