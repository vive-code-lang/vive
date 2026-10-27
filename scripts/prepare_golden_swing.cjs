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
  const sheet='data:image/png;base64,'+fs.readFileSync(path.join(root,'assets/brand/mascot/golden-swing-dance-sheet.png')).toString('base64');
  const geometry=await page.evaluate(async url=>{
    const image=new Image();image.src=url;await image.decode();
    const canvas=document.createElement('canvas');canvas.width=image.width;canvas.height=image.height;
    const context=canvas.getContext('2d');context.drawImage(image,0,0);
    const data=context.getImageData(0,0,canvas.width,canvas.height).data;
    const w=canvas.width,h=canvas.height,seen=new Uint8Array(w*h),queue=new Int32Array(w*h),groups=[];
    for(let seed=0;seed<w*h;seed++){
      if(seen[seed]||data[seed*4+3]<64)continue;
      let head=0,tail=1,minX=w,minY=h,maxX=0,maxY=0;queue[0]=seed;seen[seed]=1;
      while(head<tail){
        const pixel=queue[head++],x=pixel%w,y=Math.floor(pixel/w);
        minX=Math.min(minX,x);maxX=Math.max(maxX,x);minY=Math.min(minY,y);maxY=Math.max(maxY,y);
        for(let dy=-1;dy<=1;dy++)for(let dx=-1;dx<=1;dx++){
          const nx=x+dx,ny=y+dy;if(nx<0||nx>=w||ny<0||ny>=h)continue;
          const next=ny*w+nx;if(!seen[next]&&data[next*4+3]>=64){seen[next]=1;queue[tail++]=next;}
        }
      }
      if(tail>1000)groups.push({x:minX,y:minY,width:maxX-minX+1,height:maxY-minY+1,pixels:tail});
    }
    if(groups.length!==8)throw Error(`Expected eight connected dance silhouettes, found ${groups.length}`);
    groups.sort((a,b)=>a.y-b.y);
    const ordered=[...groups.slice(0,4).sort((a,b)=>a.x-b.x),...groups.slice(4).sort((a,b)=>a.x-b.x)];
    const cells=ordered.map(b=>({x:Math.max(0,b.x-2),y:Math.max(0,b.y-2),width:b.width+4,height:b.height+4,art_bounds:b}));
    return {width:w,height:h,cell_size:Math.max(...cells.map(b=>Math.max(b.width,b.height)))+24,cells};
  },sheet);
  const record=path.join(root,'assets/brand/mascot/dance-source.json');
  const metadata=JSON.parse(fs.readFileSync(record));
  Object.assign(metadata,geometry,{cell_detection:'Eight alpha-connected silhouettes; individual viewports exclude neighbors, equal scale and aligned foot baseline'});
  fs.writeFileSync(record,JSON.stringify(metadata,null,2)+'\n');
  console.log('Prepared compact master and eight padded dance viewports.');
 }finally{await browser.close();}
})().catch(error=>{console.error(error);process.exit(1);});
