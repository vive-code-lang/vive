/* Golden Swing GitHub art, eight-pose README GIFs, and two supporting art packs. */
const fs=require('node:fs');
const path=require('node:path');
const {pathToFileURL}=require('node:url');
const {spawnSync}=require('node:child_process');
const {chromium}=require(process.env.PLAYWRIGHT_MODULE||'playwright');
const root=path.resolve(__dirname,'..'),brand=path.join(root,'assets/brand');
const styles=JSON.parse(fs.readFileSync(path.join(brand,'mascot/styles.json')));
const palette=JSON.parse(fs.readFileSync(path.join(brand,'theme.json')));
const dance=JSON.parse(fs.readFileSync(path.join(brand,'mascot/dance-source.json')));
const voice=JSON.parse(fs.readFileSync(path.join(brand,'voice.json')));
const uri=file=>pathToFileURL(file).href;
const font=uri(path.join(root,'assets/fonts/bricolage.woff2'));
const reading=uri(path.join(root,'assets/fonts/source-sans.woff2'));
const css=`@font-face{font-family:Display;src:url('${font}');font-weight:400 800}@font-face{font-family:Reading;src:url('${reading}');font-weight:400 700}*{box-sizing:border-box}html,body{margin:0;width:100%;height:100%}body{font-family:Reading}img{display:block;object-fit:contain}h1,h2,p{margin:0}h1,h2{font-family:Display}h1{font-weight:650;letter-spacing:-.07em;line-height:.88}h2{font-weight:500;letter-spacing:-.04em;line-height:1.08}`;
function encode(args){const result=spawnSync('ffmpeg',['-hide_banner','-loglevel','error','-y',...args],{encoding:'utf8'});if(result.status!==0)throw Error(result.stderr);}
function save(page,file,transparent=false){fs.mkdirSync(path.dirname(file),{recursive:true});return page.screenshot({path:file,omitBackground:transparent});}
async function settle(page){await page.evaluate(async()=>{await document.fonts.ready;await Promise.all([...document.images].map(image=>image.decode()));await Promise.all([...document.querySelectorAll('svg image')].map(element=>{const image=new Image();image.src=element.getAttribute('href');return image.decode();}));});}

(async()=>{
 const browser=await chromium.launch({headless:true,...(process.env.CHROMIUM_PATH?{executablePath:process.env.CHROMIUM_PATH}:{})});
 const outputs=[];
 try{
  const page=await browser.newPage({deviceScaleFactor:1,reducedMotion:'reduce'});
  const local=path.join(root,'experiments/out/vive-brand/github.html');fs.mkdirSync(path.dirname(local),{recursive:true});fs.writeFileSync(local,'<!doctype html><title>Vive GitHub asset export</title>');await page.goto(uri(local));
  for(const style of styles)for(const scheme of ['light','dark']){
   const roles=palette[scheme],image=uri(path.join(brand,'mascot',style.id+'.png'));
   const dest=style.id==='golden-swing'?path.join(brand,'social/github'):path.join(brand,'supporting',style.id);
   await page.setViewportSize({width:1000,height:1000});
   for(const shape of ['square','circle']){
    await page.setContent(`<style>${css}body{display:grid;place-items:center;background:transparent}.field{width:1000px;height:1000px;display:grid;place-items:center;background:${roles.canvas};border-radius:${shape==='circle'?'50%':'0'}}img{width:770px;height:770px}</style><div class="field"><img src="${image}" alt="${style.name}"></div>`);await settle(page);
    const file=path.join(dest,`avatar-${shape}-${scheme}.png`);await save(page,file,true);outputs.push(path.relative(brand,file));
   }
   await page.setViewportSize({width:1280,height:640});
   await page.setContent(`<style>${css}body{background:${roles.canvas};color:${roles.text};display:grid;grid-template-columns:1fr 530px;gap:32px;padding:65px 72px;align-items:center}h1{font-size:140px;margin-bottom:30px}h2{font-size:56px;margin-bottom:26px}p{font-size:24px;color:${roles.muted};max-width:28ch}small{display:block;font-size:17px;color:${roles.muted};margin-top:32px}img{width:530px;height:490px}</style><div><h1>vive</h1><h2>Built for<br>agents.</h2><p>${voice.tagline}</p><small>vive-code-lang/vive</small></div><img src="${image}" alt="${style.name} with white mobility canes">`);await settle(page);
   const file=path.join(dest,`repository-preview-${scheme}.png`);await save(page,file);outputs.push(path.relative(brand,file));
   if(style.id!=='golden-swing'){
    await page.setViewportSize({width:512,height:512});await page.setContent(`<style>${css}body{background:transparent}img{width:512px;height:512px;padding:30px}</style><img src="${image}" alt="${style.name}">`);await settle(page);
    await save(page,path.join(dest,'sticker.png'),true);
   }
  }
  const sheet=uri(path.join(brand,'mascot/golden-swing-dance-sheet.png'));
  for(const scheme of ['light','dark']){
   const roles=palette[scheme],frames=path.join(root,'experiments/out/vive-brand/readme',scheme);fs.mkdirSync(frames,{recursive:true});
   await page.setViewportSize({width:1600,height:600});
   const sprite=frame=>{const cell=dance.cells[frame],size=dance.cell_size;return `<svg width="560" height="560" viewBox="0 0 ${size} ${size}" aria-label="Golden Swing jiving with white mobility canes"><svg x="${(size-cell.width)/2}" y="${size-12-cell.height}" width="${cell.width}" height="${cell.height}" viewBox="${cell.x} ${cell.y} ${cell.width} ${cell.height}" overflow="hidden"><image href="${sheet}" width="${dance.width}" height="${dance.height}"/></svg></svg>`;};
   for(let frame=0;frame<32;frame++){
    const caption=voice.dance_captions[Math.floor(frame/16)];
    await page.setContent(`<style>${css}body{display:grid;grid-template-columns:1fr 560px;gap:70px;padding:20px 100px 20px 92px;align-items:center;background:${roles.canvas};color:${roles.text}}h1{font-size:156px;margin-bottom:38px}h2{font-size:60px;margin-bottom:24px}p{font-size:28px;color:${roles.muted}}small{display:block;font-size:24px;color:${roles.accent};margin-top:42px}svg{display:block;overflow:hidden}</style><div><h1>vive</h1><h2>${voice.headline}</h2><p>${voice.tagline}</p><small>${caption}</small></div>${sprite(frame%8)}`);await settle(page);await save(page,path.join(frames,`${String(frame).padStart(2,'0')}.png`));
   }
   const destination=path.join(brand,'readme',`vive-readme-${scheme}`);
   fs.copyFileSync(path.join(frames,'00.png'),destination+'.png');
   encode(['-framerate','8','-i',path.join(frames,'%02d.png'),'-vf','split[a][b];[a]palettegen=stats_mode=diff[p];[b][p]paletteuse=dither=bayer:bayer_scale=4','-loop','0',destination+'.gif']);
   encode(['-framerate','8','-i',path.join(frames,'%02d.png'),'-c:v','libvpx-vp9','-crf','32','-b:v','0','-pix_fmt','yuv420p','-an',destination+'.webm']);
   outputs.push(`readme/vive-readme-${scheme}.gif`,`readme/vive-readme-${scheme}.webm`);
  }
  fs.writeFileSync(path.join(brand,'github-export.json'),JSON.stringify({primary:'golden-swing',supporting:['jive-club','soft-shuffle'],readmeAnimation:{poses:8,frames:32,fps:8,seconds:4,source:'mascot/golden-swing-dance-sheet.png',method:'Generated cane-dance poses; four repeated eight-pose cycles and two editorial captions, no articulated rig',reducedMotion:'Static light/dark posters selected by the README picture element'},renderer:browser.version(),outputs},null,2)+'\n');
  console.log('Rendered Golden Swing GitHub art, two supporting packs and light/dark eight-pose README GIF/WebM loops.');
 }finally{await browser.close();}
})().catch(error=>{console.error(error);process.exit(1);});
