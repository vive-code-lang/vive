/* Three editorial beats with bounded dance bursts and readable, variable holds. */
const fs=require('node:fs');
const path=require('node:path');
const {pathToFileURL}=require('node:url');
const escape=value=>value.replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;');

exports.renderReadme=async function(page,{root,brand,voice,palette,dance,css,settle,save,encode}){
 const outputs=[],sequence=voice.readme_sequence;
 const sheet=pathToFileURL(path.join(brand,'mascot/golden-swing-dance-sheet.png')).href;
 const sprite=frame=>{const cell=dance.cells[frame],size=dance.cell_size;return `<svg width="520" height="520" viewBox="0 0 ${size} ${size}" aria-label="Linked Yuzus jiving with white mobility canes"><svg x="${(size-cell.width)/2}" y="${size-12-cell.height}" width="${cell.width}" height="${cell.height}" viewBox="${cell.x} ${cell.y} ${cell.width} ${cell.height}" overflow="hidden"><image href="${sheet}" width="${dance.width}" height="${dance.height}"/></svg></svg>`;};
 let totalFrames=0,totalSeconds=0;
 for(const scheme of ['light','dark']){
  const roles=palette[scheme],frames=path.join(root,'experiments/out/vive-brand/readme-story',scheme);
  fs.mkdirSync(frames,{recursive:true});await page.setViewportSize({width:1600,height:600});
  const words=(slide,opacity=1)=>`<div class="words" style="opacity:${opacity}"><h2>${slide.headline.map(escape).join('<br>')}</h2><p>${escape(slide.subline)}</p></div>`;
  const timeline=[];
  const capture=async(slide,pose,duration,next=null,blend=0)=>{
   const content=words(slide,1-blend)+(next?words(next,blend):'');
   await page.setContent(`<style>${css}body{display:grid;grid-template-columns:minmax(0,1fr) 520px;gap:70px;padding:35px 92px;align-items:center;background:${roles.canvas};color:${roles.text}}h1{font-size:132px;margin-bottom:40px}.copy{height:470px;display:flex;flex-direction:column;justify-content:center}.stage{position:relative;height:245px}.words{position:absolute;inset:0}h2{font-size:60px;font-weight:600;line-height:1.08;margin-bottom:26px}p{font-size:29px;line-height:1.4;max-width:36ch;color:${roles.muted}}svg{display:block;overflow:hidden}</style><div class="copy"><h1>vive</h1><div class="stage">${content}</div></div>${sprite(pose)}`);
   await settle(page);
   const overflow=await page.evaluate(()=>[...document.querySelectorAll('.words')].some(node=>node.scrollHeight>node.clientHeight+1));
   if(overflow)throw Error(`README copy overflows: ${slide.id}`);
   const name=`${String(timeline.length).padStart(3,'0')}.png`;
   await save(page,path.join(frames,name));timeline.push({file:name,duration});
  };
  for(let index=0;index<sequence.length;index++){
   const slide=sequence[index],next=sequence[(index+1)%sequence.length];
   // Five seconds of fully readable copy. Dance for two cycles, then hold.
   for(let pose=0;pose<16;pose++)await capture(slide,pose%8,pose===0?1:pose===15?2.25:pose%2?.12:.13);
   // A short crossfade changes the words; no marquee or moving text.
   for(const blend of [.25,.5,.75])await capture(slide,0,.08,next,blend);
  }
  const destination=path.join(brand,'readme',`vive-readme-${scheme}`);
  fs.copyFileSync(path.join(frames,'000.png'),destination+'.png');
  const list=path.join(frames,'timing.ffconcat');
  fs.writeFileSync(list,'ffconcat version 1.0\n'+timeline.map(frame=>`file '${frame.file}'\noption framerate 100\nduration ${frame.duration}\n`).join('')+`file '${timeline.at(-1).file}'\noption framerate 100\n`);
  const input=['-f','concat','-safe','0','-i',list];
  encode([...input,'-vf','split[a][b];[a]palettegen=max_colors=192:stats_mode=diff[p];[b][p]paletteuse=dither=bayer:bayer_scale=4:diff_mode=rectangle','-fps_mode','vfr','-loop','0',destination+'.gif']);
  encode([...input,'-c:v','libvpx-vp9','-crf','32','-b:v','0','-pix_fmt','yuv420p','-fps_mode','vfr','-an',destination+'.webm']);
  totalFrames=timeline.length;totalSeconds=timeline.reduce((sum,row)=>sum+row.duration,0);
  outputs.push(`readme/vive-readme-${scheme}.gif`,`readme/vive-readme-${scheme}.webm`);
 }
 return {outputs,animation:{poses:8,authoredFrames:totalFrames,seconds:Number(totalSeconds.toFixed(2)),timing:'Variable frame durations: five seconds per copy beat, with two dance cycles and a resting pose; 240ms text crossfades',sequence:sequence.map(slide=>slide.id),source:'mascot/golden-swing-dance-sheet.png',method:'Generated cane-dance poses with browser-composed editorial sequence; no articulated rig',reducedMotion:'Static light/dark posters retain the owner-selected vision/syntax headline and supporting line'}};
};
