/* Inspect the rendered README using Chromium's actual Chrome DevTools Protocol. */
const fs=require('node:fs');
const path=require('node:path');
const assert=require('node:assert/strict');
const {chromium}=require(process.env.PLAYWRIGHT_MODULE||'playwright');
const root=path.resolve(__dirname,'..');
const origin=process.env.VIVE_DOCS_URL||'http://127.0.0.1:8787';
(async()=>{
 const browser=await chromium.launch({headless:true,...(process.env.CHROMIUM_PATH?{executablePath:process.env.CHROMIUM_PATH}:{})});
 const matrix=[],errors=[],origins=new Set();
 try{
  const page=await browser.newPage({deviceScaleFactor:1});
  const devtools=await page.context().newCDPSession(page);
  for(const domain of ['DOM','CSS','Page','Network'])await devtools.send(domain+'.enable');
  devtools.on('Network.requestWillBeSent',event=>{if(event.request.url.startsWith('http'))origins.add(new URL(event.request.url).origin);});
  page.on('pageerror',error=>errors.push(error.message));
  page.on('response',response=>{if(response.status()>=400)errors.push(`${response.status()} ${response.url()}`);});
  for(const scheme of ['light','dark'])for(const motion of ['no-preference','reduce'])for(const [viewport,width,height] of [['desktop',1440,1000],['tablet',768,1024],['small-mobile',320,812]]){
   await page.setViewportSize({width,height});await page.emulateMedia({colorScheme:scheme,reducedMotion:motion});await page.goto(origin+'/readme.html');
   await page.evaluate(()=>Promise.all([...document.images].map(image=>image.decode())));
   const summary=await page.evaluate(()=>({width:innerWidth,scrollWidth:document.documentElement.scrollWidth,text:document.querySelector('article').innerText,images:[...document.images].map(image=>({src:image.currentSrc,width:image.naturalWidth,height:image.naturalHeight,renderedWidth:image.getBoundingClientRect().width}))}));
   assert(summary.scrollWidth<=width+1,JSON.stringify(summary));
   assert.equal(summary.images.length,2);
   assert(summary.images[1].src.endsWith('/assets/brand/readme/humans-sign.svg'));
   assert(summary.images[0].src.endsWith(`/assets/brand/readme/vive-readme-${scheme}.${motion==='reduce'?'png':'gif'}`));
   assert(!/\bi64\b|ultimate test|The Vive identity|syntax is a control|still yours to choose/i.test(summary.text));
   assert(summary.text.includes('A programming language for AI agents.'));
   assert(!/DefraDB|agent-built systems|agent-assisted systems/i.test(summary.text));
   assert(summary.text.split(/\s+/).length<330,'README should stay concise');
   assert(summary.images.every(image=>image.width>0&&image.renderedWidth<=width));
   const {root:document}=await devtools.send('DOM.getDocument',{depth:0});
   const {nodeId}=await devtools.send('DOM.querySelector',{nodeId:document.nodeId,selector:'article'});
   const computed=await devtools.send('CSS.getComputedStyleForNode',{nodeId});
   const colors=Object.fromEntries(computed.computedStyle.filter(row=>['color','background-color','font-size','line-height'].includes(row.name)).map(row=>[row.name,row.value]));
   matrix.push({scheme,motion,viewport,width,scrollWidth:summary.scrollWidth,images:summary.images,computed:colors});
   if(motion==='reduce'&&viewport!=='tablet'){
    const metrics=await devtools.send('Page.getLayoutMetrics');
    const screenshot=await devtools.send('Page.captureScreenshot',{format:'png',captureBeyondViewport:true,clip:{x:0,y:0,width,height:Math.ceil(metrics.cssContentSize.height),scale:1}});
    const file=path.join(root,`docs/vive/results/screenshots/readme-devtools-${viewport}-${scheme}.png`);fs.mkdirSync(path.dirname(file),{recursive:true});fs.writeFileSync(file,Buffer.from(screenshot.data,'base64'));
   }
  }
  assert.deepEqual(errors,[]);assert.deepEqual([...origins],[new URL(origin).origin]);
  const source=fs.readFileSync(path.join(root,'README.md'),'utf8');
  assert(!/assets\/mascots|round-0|Clover|Nori|i64|DefraDB|The Vive identity/.test(source));
  assert(source.includes('white mobility canes'));
  assert(source.includes('Keep the vision. Skip the syntax.'));
  assert(source.includes("Your ideas didn't ask you to learn another programming language."));
  assert(!/Humans welcome|Tokens aren.t free/i.test(source));
  await page.locator('article summary').click();
  assert(await page.locator('article details pre').isVisible());
  const report={tool:'Chrome DevTools Protocol through a Chromium CDP session',version:browser.version(),url:origin+'/readme.html',scope:'Actual README source in a local GitHub-style renderer; GitHub controls its own page CSS',matrix,errors,requestOrigins:[...origins],checks:['Three-beat Golden Swing GIF in both themes','Vector human-warning placard','Native expandable local-atlas setup','Static posters selected for reduced motion','Agent-first copy and cane-aware image description; no internal benchmark names','No retired theme images or design-history prose','Concise README under 330 rendered words','Mobile/tablet/desktop overflow and loaded-image inspection','DOM and computed-style inspection plus screenshots via CDP'],limitation:'Local rendering cannot guarantee GitHub sanitizer/CDN behavior; remote GitHub review is recorded separately when available'};
  fs.writeFileSync(path.join(root,'docs/vive/results/readme-devtools.json'),JSON.stringify(report,null,2)+'\n');
  console.log(`Chrome DevTools: ${matrix.length} README theme/motion/viewport cases passed`);
 }finally{await browser.close();}
})().catch(error=>{console.error(error);process.exit(1);});
