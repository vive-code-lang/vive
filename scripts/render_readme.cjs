/* Readable caption holds with a continuous dance and a steady loop. */
const fs=require('node:fs');
const path=require('node:path');
const {pathToFileURL}=require('node:url');
const {spawnSync}=require('node:child_process');
const escape=value=>value.replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;');

exports.renderReadme=async function(page,{root,brand,voice,palette,dance,css,settle,save,encode}){
 const outputs=[],sequence=voice.readme_sequence;
 const sheet=pathToFileURL(path.join(brand,'mascot/golden-swing-dance-sheet.png')).href;
 const sprite=frame=>{const cell=dance.cells[frame],size=dance.cell_size;return `<svg width="520" height="520" viewBox="0 0 ${size} ${size}" aria-label="Linked Yuzus jiving with white mobility canes"><svg x="${(size-cell.width)/2}" y="${size-12-cell.height}" width="${cell.width}" height="${cell.height}" viewBox="${cell.x} ${cell.y} ${cell.width} ${cell.height}" overflow="hidden"><image href="${sheet}" width="${dance.width}" height="${dance.height}"/></svg></svg>`;};
 const fps=8,framesPerBeat=40;
 let totalFrames=0,totalSeconds=0;
 for(const scheme of ['light','dark']){
  const roles=palette[scheme],frames=path.join(root,'experiments/out/vive-brand/readme-story',scheme);
  fs.mkdirSync(frames,{recursive:true});await page.setViewportSize({width:1280,height:480});
  const words=(slide,opacity=1)=>`<div class="words" style="opacity:${opacity}"><h2>${slide.headline.map(escape).join('<br>')}</h2><p>${escape(slide.subline)}</p></div>`;
  const timeline=[],cache=new Map();
  const capture=async(slide,pose,duration,next=null,blend=0)=>{
   const key=`${slide.id}:${pose}:${blend}`;
   if(cache.has(key)){timeline.push({file:cache.get(key),duration});return;}
   const content=words(slide,1-blend)+(next?words(next,blend):'');
   await page.setContent(`<style>${css}body{display:grid;grid-template-columns:minmax(0,1fr) 416px;gap:56px;padding:28px 73.6px;align-items:center;background:${roles.readme_canvas};color:${roles.text}}h1{font-size:105.6px;margin-bottom:32px}.copy{height:376px;display:flex;flex-direction:column;justify-content:center}.stage{position:relative;height:196px}.words{position:absolute;inset:0}h2{font-size:48px;font-weight:600;line-height:1.08;margin-bottom:20.8px}p{font-size:23.2px;line-height:1.4;max-width:36ch;color:${roles.muted}}svg{display:block;overflow:hidden}body>svg{width:416px;height:416px}</style><div class="copy"><h1>vive</h1><div class="stage">${content}</div></div>${sprite(pose)}`);
   await settle(page);
   const overflow=await page.evaluate(()=>[...document.querySelectorAll('.words')].some(node=>node.scrollHeight>node.clientHeight+1));
   if(overflow)throw Error(`README copy overflows: ${slide.id}`);
   const name=`${String(timeline.length).padStart(3,'0')}.png`;
   await save(page,path.join(frames,name));cache.set(key,name);timeline.push({file:name,duration});
  };
  for(let index=0;index<sequence.length;index++){
   const slide=sequence[index],next=sequence[(index+1)%sequence.length];
   // The copy holds; the dancers do not. Five complete cycles preserve the loop seam.
   for(let frame=0;frame<framesPerBeat;frame++){
    const blend=frame>=framesPerBeat-2?(frame-(framesPerBeat-3))/3:0;
    await capture(slide,frame%8,1/fps,blend?next:null,blend);
   }
  }
  const destination=path.join(brand,'readme',`vive-readme-${scheme}`);
  fs.copyFileSync(path.join(frames,'000.png'),destination+'.png');
  const list=path.join(frames,'timing.ffconcat');
  fs.writeFileSync(list,'ffconcat version 1.0\n'+timeline.map(frame=>`file '${frame.file}'\noption framerate 100\nduration ${frame.duration}\n`).join('')+`file '${timeline.at(-1).file}'\noption framerate 100\n`);
  const input=['-f','concat','-safe','0','-i',list];
  const seconds=sequence.length*framesPerBeat/fps;
  // Trim the concat sentinel: it supplies the last duration, never an extra end frame.
  encode([...input,'-t',String(seconds),'-vf',`fps=${fps},split[a][b];[a]palettegen=max_colors=192:stats_mode=full[p];[b][p]paletteuse=dither=bayer:bayer_scale=4:diff_mode=rectangle`,'-loop','0',destination+'.gif']);
  if(process.env.GIFSICLE){
   const optimized=destination+'.optimized.gif';
   const result=spawnSync(process.env.GIFSICLE,['-O3','--lossy=30',destination+'.gif','-o',optimized],{encoding:'utf8'});
   if(result.status!==0)throw Error(result.stderr||'GIF optimization failed');
   fs.renameSync(optimized,destination+'.gif');
  }
  encode([...input,'-t',String(seconds),'-vf',`fps=${fps}`,'-c:v','libvpx-vp9','-crf','32','-b:v','0','-pix_fmt','yuv420p','-an',destination+'.webm']);
  totalFrames=timeline.length;totalSeconds=timeline.reduce((sum,row)=>sum+row.duration,0);
  outputs.push(`readme/vive-readme-${scheme}.gif`,`readme/vive-readme-${scheme}.webm`);
 }
 return {outputs,animation:{poses:8,authoredFrames:totalFrames,seconds:Number(totalSeconds.toFixed(2)),fps,width:1280,height:480,optimization:process.env.GIFSICLE?'Gifsicle -O3 --lossy=30':'FFmpeg palette only',timing:'Steady 8fps pose cadence (120/130ms GIF frames); 4.75-second caption holds and 250ms text crossfades. Continuous dancing through every caption and the loop seam.',sequence:sequence.map(slide=>slide.id),source:'mascot/golden-swing-dance-sheet.png',method:'Generated cane-dance poses with browser-composed editorial sequence; no articulated rig',reducedMotion:'Static light/dark posters retain the owner-selected vision/syntax headline and supporting line'}};
};
