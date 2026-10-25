/* Export authored vector icons and browser-composed README covers. */
const fs = require('node:fs');
const path = require('node:path');
const {pathToFileURL} = require('node:url');
const {chromium} = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
const root = path.resolve(__dirname, '..');
const assets = path.join(root, 'assets');
const icons = path.join(assets, 'mascots/yuzu-icons');
const art = path.join(assets, 'mascots/round-03');
(async () => {
  const browser = await chromium.launch({headless: true, ...(process.env.CHROMIUM_PATH ? {executablePath: process.env.CHROMIUM_PATH} : {})});
  try {
    const page = await browser.newPage({deviceScaleFactor: 1, reducedMotion: 'reduce'});
    const svg = fs.readFileSync(path.join(icons, 'favicon.svg'), 'utf8');
    for (const [name, size, maskable] of [['favicon-16',16], ['favicon-32',32], ['favicon-48',48], ['apple-touch-icon',180], ['icon-192',192], ['icon-512',512], ['maskable-512',512,true]]) {
      await page.setViewportSize({width:size, height:size});
      await page.setContent(`<style>html,body{margin:0;width:100%;height:100%;display:grid;place-items:center;${maskable?'background:#fff5dd':''}}svg{width:${maskable?65:100}%;height:${maskable?65:100}%}</style>${svg}`);
      await page.screenshot({path:path.join(icons,name+'.png'), omitBackground:!maskable});
    }
    const sizes=[16,32,48], directory=Buffer.alloc(6+sizes.length*16);
    directory.writeUInt16LE(1,2);directory.writeUInt16LE(sizes.length,4);
    let offset=directory.length;
    const frames=sizes.map((size,index)=>{
      const png=fs.readFileSync(path.join(icons,`favicon-${size}.png`));
      const entry=6+index*16;
      directory[entry]=size;directory[entry+1]=size;
      directory.writeUInt16LE(1,entry+4);directory.writeUInt16LE(32,entry+6);
      directory.writeUInt32LE(png.length,entry+8);directory.writeUInt32LE(offset,entry+12);
      offset+=png.length;return png;
    });
    fs.writeFileSync(path.join(icons,'favicon.ico'),Buffer.concat([directory,...frames]));
    // A local HTML document permits self-hosted fonts and source art without a server.
    const document=path.join(root,'experiments/out/yuzu-assets/export.html');
    fs.mkdirSync(path.dirname(document),{recursive:true});
    fs.writeFileSync(document,'<!doctype html><html lang="en"><title>Vive asset export</title><body></body></html>');
    await page.goto(pathToFileURL(document).href);
    const font = pathToFileURL(path.join(assets,'fonts/bricolage.woff2')).href;
    const bodyFont = pathToFileURL(path.join(assets,'fonts/source-sans.woff2')).href;
    const image = pathToFileURL(path.join(art,'originals/19-yuzu-jive-club.png')).href;
    await page.setViewportSize({width:104,height:88});
    await page.setContent(`<style>html,body{margin:0;width:104px;height:88px}img{display:block;width:104px;height:88px;object-fit:contain}</style><img src="${image}" alt="Linked dancing Yuzus">`);
    await page.evaluate(()=>document.querySelector('img').decode());
    await page.screenshot({path:path.join(icons,'header-duo.png'),omitBackground:true});
    for (const scheme of ['light','dark']) for (const format of ['readme','og']) {
      const width=format==='readme'?1600:1200,height=format==='readme'?600:630;
      await page.setViewportSize({width,height});
      const artWidth=format==='readme'?640:490;
      const canvas=scheme==='light'?'#FFF5DD':'#142B26', ink=scheme==='light'?'#193733':'#FFF5DD', muted=scheme==='light'?'#47665B':'#B4CFBE';
      await page.setContent(`<style>@font-face{font-family:Display;src:url('${font}')}@font-face{font-family:Body;src:url('${bodyFont}')}*{box-sizing:border-box}html,body{margin:0;width:${width}px;height:${height}px;background:${canvas};color:${ink}}body{padding:64px ${format==='readme'?90:60}px;display:grid;grid-template-columns:1fr ${artWidth}px;gap:40px;align-items:center}h1{font:650 ${format==='readme'?142:120}px/.85 Display;letter-spacing:-8px;margin:0 0 30px}h2{font:500 46px/1.08 Display;letter-spacing:-2px;margin:0 0 24px}p{font:24px/1.45 Body;margin:0;max-width:490px;color:${muted}}small{font:18px Body;display:block;margin-top:28px;color:${muted}}img{width:${artWidth}px;height:460px;object-fit:contain}</style><div><h1>vive</h1><h2>Think deeply.<br>Ship smaller.</h2><p>A language research lab for agent-built systems.</p><small>From jive. With a little sunshine.</small></div><img src="${image}" alt="Linked dancing Yuzus">`);
      await page.evaluate(async () => {await document.fonts.ready;await Promise.all([...document.images].map(image=>image.decode()));});
      await page.screenshot({path:path.join(art,`${format}-${scheme}.png`)});
    }
  } finally {await browser.close();}
})().catch(error => {console.error(error); process.exit(1);});
