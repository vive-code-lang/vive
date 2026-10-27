/* Raster exports from Vive's vector masters and real command-output captures. */
const fs = require('fs');
const path = require('path');
const {spawnSync} = require('child_process');
const {chromium} = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
const root = path.resolve(__dirname, '..');
const assets = path.join(root, 'assets');
const colors = JSON.parse(fs.readFileSync(path.join(assets, 'brand/theme.json'), 'utf8')).dark;
const plan = JSON.parse(fs.readFileSync(path.join(assets, 'brand/render-plan.json'), 'utf8'));
const escape = value => value.replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;');

async function main() {
  const browser = await chromium.launch({headless:true,...(process.env.CHROMIUM_PATH ? {executablePath:process.env.CHROMIUM_PATH} : {})});
  const page = await browser.newPage({deviceScaleFactor:1,reducedMotion:'reduce'});
  try {
    for (const item of plan) {
      const source = fs.readFileSync(path.join(assets,item.source),'utf8');
      const destination = path.join(assets,item.destination);
      fs.mkdirSync(path.dirname(destination),{recursive:true});
      await page.setViewportSize({width:item.width,height:item.height});
      await page.setContent(`<style>html,body{margin:0;width:100%;height:100%;background:transparent}svg{display:block;width:100%;height:100%}</style>${source}`);
      await page.screenshot({path:destination,omitBackground:true});
    }
    console.log(`Rendered ${plan.length} PNG assets from outlined SVG masters.`);
    await page.emulateMedia({reducedMotion:'no-preference'});
    for (const theme of ['light','dark']) {
      const directory=path.join(root,'experiments/out/vive-brand/frames',theme);fs.mkdirSync(directory,{recursive:true});
      await page.setViewportSize({width:256,height:256});
      await page.setContent(`<style>html,body{margin:0;width:100%;height:100%}svg{width:100%;height:100%;display:block}</style>${fs.readFileSync(path.join(assets,`brand/animations/vive-mark-${theme}.svg`),'utf8')}`);
      await page.evaluate(()=>document.getAnimations().forEach(animation=>animation.pause()));
      for(let frame=0;frame<24;frame++) {
        await page.evaluate(time=>document.getAnimations().forEach(animation=>{animation.currentTime=time}),frame*45);
        await page.screenshot({path:path.join(directory,`${String(frame).padStart(2,'0')}.png`)});
      }
    }
    await page.emulateMedia({reducedMotion:'reduce'});
    const transcript=[];
    for(const command of [
      ['./vive','--version'],
      ['./vive','check','examples/prototype/kernel.vive'],
      ['./vive','run','examples/prototype/kernel.vive','--input','10']
    ]) {
      const result=spawnSync(command[0],command.slice(1),{cwd:root,encoding:'utf8'});
      if(result.status!==0)throw new Error(result.stderr || 'CLI command failed');
      transcript.push({command,stdout:result.stdout,exitCode:result.status});
    }
    fs.writeFileSync(path.join(assets,'brand/animations/cli-transcript.json'),JSON.stringify({scope:'Actual command output; GIF playback timing is edited and does not measure compilation latency',commands:transcript},null,2)+'\n');
    const sourceFont=fs.readFileSync(path.join(assets,'fonts/source-code.woff2')).toString('base64');
    const sansFont=fs.readFileSync(path.join(assets,'fonts/source-sans.woff2')).toString('base64');
    const frames=path.join(root,'experiments/out/vive-brand/cli-frames');fs.mkdirSync(frames,{recursive:true});
    await page.setViewportSize({width:1100,height:740});
    for(let frame=0;frame<transcript.length;frame++) {
      const lines=transcript.slice(0,frame+1).map(row=>`<div class="entry"><div class="prompt">$ ${escape(row.command.join(' '))}</div><pre>${escape(row.stdout.trim())}</pre></div>`).join('');
      await page.setContent(`<style>@font-face{font-family:Code;src:url(data:font/woff2;base64,${sourceFont})}@font-face{font-family:Body;src:url(data:font/woff2;base64,${sansFont})}*{box-sizing:border-box}html,body{margin:0;background:${colors.canvas};color:${colors.text};width:100%;height:100%;font:18px/1.5 Body}header{display:flex;justify-content:space-between;align-items:center;padding:26px 36px;border-bottom:1px solid ${colors.line}}header strong{font-size:24px;font-weight:650;letter-spacing:-.04em}header span{color:${colors.muted};font-size:15px}main{padding:26px 36px}.entry{margin-bottom:22px}.prompt{font:16px/1.5 Code;color:${colors.accent};white-space:pre}pre{font:14px/1.45 Code;white-space:pre-wrap;margin:10px 0 0;color:${colors.text}}footer{position:absolute;bottom:21px;left:36px;font-size:13px;color:${colors.muted}}</style><header><strong>vive</strong><span>Executable arithmetic subset / actual command output</span></header><main>${lines}</main><footer>Playback timing is edited. This is a recorded walkthrough, not a compiler-speed benchmark.</footer>`);
      await page.evaluate(()=>document.fonts.ready);
      await page.screenshot({path:path.join(frames,`${frame}.png`)});
    }
    fs.writeFileSync(path.join(assets,'brand/render-environment.json'),JSON.stringify({renderer:'Chromium via Playwright',engineVersion:browser.version(),svgTypography:'Outlined from the bundled OFL fonts',assetCount:plan.length},null,2)+'\n');
    console.log('Captured animated mark frames and three real Vive CLI commands.');
  } finally {await browser.close();}
}
main().catch(error=>{console.error(error);process.exit(1)});
