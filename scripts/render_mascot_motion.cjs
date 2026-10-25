/* Render animation compositions in Chromium, then encode opt-in GIF/WebM downloads. */
const fs = require('node:fs');
const path = require('node:path');
const {spawnSync} = require('node:child_process');
const {chromium} = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
const root = path.resolve(__dirname,'..');
const assets = path.join(root,'assets/mascots');
const round = process.env.VIVE_MASCOT_ROUND || 'round-02';
const concepts = JSON.parse(fs.readFileSync(path.join(assets,round,'concepts.json')));
const palettes = JSON.parse(fs.readFileSync(path.join(assets,'themes.json'))).palettes;
function command(args) {const r=spawnSync('ffmpeg',['-hide_banner','-loglevel','error','-y',...args],{encoding:'utf8'});if(r.status!==0)throw Error(r.stderr || 'FFmpeg unavailable');}
(async()=>{
 const browser=await chromium.launch({headless:true,...(process.env.CHROMIUM_PATH?{executablePath:process.env.CHROMIUM_PATH}:{})});
 try {
  const page=await browser.newPage({viewport:{width:480,height:480},reducedMotion:'no-preference',deviceScaleFactor:1});
  for(const c of concepts)for(const scheme of ['light','dark']) {
   const key=c.id.includes('citrus')||c.id.includes('yuzu')?'yuzu':'clover';
   const roles=palettes[key][scheme];
   const svg=fs.readFileSync(path.join(assets,`generated/motion/${c.id}.svg`),'utf8');
   await page.setContent(`<style>html,body{margin:0;width:480px;height:480px;background:${roles.canvas}}svg{display:block}</style>${svg}`);
   await page.evaluate(async()=>{const image=new Image();image.src=document.querySelector('svg image').getAttribute('href');await image.decode();document.getAnimations().forEach(a=>a.pause());});
   const frames=path.join(root,'experiments/out/mascot-motion',c.id,scheme);fs.mkdirSync(frames,{recursive:true});
   for(let frame=0;frame<30;frame++) {
    await page.evaluate(time=>document.getAnimations().forEach(a=>a.currentTime=time),frame*2000/30);
    await page.screenshot({path:path.join(frames,String(frame).padStart(2,'0')+'.png')});
   }
   const destination=path.join(assets,'generated/motion',`${c.id}-${scheme}`);
   fs.copyFileSync(path.join(frames,'00.png'),destination+'-poster.png');
   command(['-framerate','15','-i',path.join(frames,'%02d.png'),'-vf','split[s0][s1];[s0]palettegen=stats_mode=diff[p];[s1][p]paletteuse=dither=bayer:bayer_scale=4','-loop','0',destination+'.gif']);
   command(['-framerate','15','-i',path.join(frames,'%02d.png'),'-c:v','libvpx-vp9','-crf','34','-b:v','0','-pix_fmt','yuv420p','-an',destination+'.webm']);
   console.log(`${c.id}: ${scheme} GIF/WebM, 30 actual motion frames + static poster`);
  }
 }finally{await browser.close();}
})().catch(e=>{console.error(e);process.exit(1)});
