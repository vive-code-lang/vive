#!/usr/bin/env python3
"""Package and validate the approved Golden Swing identity exports."""
import hashlib
import json
from pathlib import Path
import shutil
import struct
import zipfile
from PIL import Image

ROOT=Path(__file__).resolve().parents[1]
ASSETS=ROOT/'assets'
BRAND=ASSETS/'brand'


def gif(frames,destination,durations):
    images=[Image.open(path).convert('RGB') for path in frames]
    sheet=Image.new('RGB',(images[0].width,images[0].height*len(images)))
    for index,frame in enumerate(images):sheet.paste(frame,(0,index*frame.height))
    palette=sheet.quantize(colors=256)
    indexed=[image.quantize(palette=palette,dither=Image.Dither.NONE) for image in images]
    indexed[0].save(destination,save_all=True,append_images=indexed[1:],duration=durations,loop=0,disposal=2,optimize=False)


def main():
    plan=json.loads((BRAND/'render-plan.json').read_text())
    for item in plan:
        image=Image.open(ASSETS/item['destination']);assert image.size==(item['width'],item['height']),item
    icon_data=[(size,(BRAND/f'icons/favicon-{size}.png').read_bytes()) for size in [16,32,48]]
    offset=6+16*len(icon_data);directory=[];payload=[]
    for size,data in icon_data:
        directory.append(struct.pack('<BBBBHHII',size,size,0,0,1,32,len(data),offset));payload.append(data);offset+=len(data)
    (BRAND/'icons/favicon.ico').write_bytes(struct.pack('<HHH',0,1,len(icon_data))+b''.join(directory)+b''.join(payload))
    for theme in ['light','dark']:
        frames=sorted((ROOT/f'experiments/out/vive-brand/frames/{theme}').glob('*.png'))
        assert len(frames)==24
        gif(frames,BRAND/f'animations/vive-mark-{theme}.gif',[45]*23+[1800])
    cli_frames=sorted((ROOT/'experiments/out/vive-brand/cli-frames').glob('*.png'));assert len(cli_frames)==3
    gif(cli_frames,BRAND/'animations/vive-cli.gif',[1400,2200,3400])
    shutil.copy2(cli_frames[-1],BRAND/'animations/vive-cli-poster.png')
    (BRAND/'README.md').write_text('# Vive brand assets\n\nButter & Ink is the approved light/dark palette. Golden Swing is the primary identity: linked dancing Yuzus in dark glasses with white mobility canes. Jive Club and Soft Shuffle are supporting art.\n\nUse [the design identity and GitHub asset guide](../../docs/design-identity.md) to choose an export and check its usage, colors and motion.\n\n- `social/github/`: ready-to-upload avatars and 1280 x 640 repository previews.\n- `readme/`: light/dark animated GIF covers, static posters and WebM versions.\n- `logo/`: standalone mark, wordmark and horizontal/stacked lockups; portable SVG and PNG at three scales.\n- `icons/`: simplified vector favicon, 16/32/48 ICO and app icons.\n- `supporting/jive-club/` and `supporting/soft-shuffle/`: alternate GitHub art and stickers.\n- `mascot/`: approved source art, exact prompts and the eight-pose dance source.\n- `voice.json`: agent-first headlines, taglines and dance captions.\n- `identity-lock.json`: approved roles, palette and source hashes.\n- `brand-manifest.json`: production file inventory, dimensions and checksums.\n\nThe illustrated SVGs embed a compact raster mascot with outlined vector lettering. Full-resolution art drives the GitHub covers. Small favicons use authored vector shapes. Fonts retain their bundled OFL licenses.\n\nRun `make brand` to regenerate production exports and this guide. Edit the guide text in `scripts/finalize_brand_assets.py` so regeneration preserves it. `make mascot-motion` creates optional supporting loops. `./vive docs` generates ZIP downloads outside Git.\n')
    files=[]
    for path in sorted(BRAND.rglob('*')):
        if not path.is_file() or path.name in ['brand-manifest.json','vive-brand-kit.zip'] or 'generated' in path.relative_to(BRAND).parts:continue
        record=dict(path=str(path.relative_to(BRAND)),bytes=path.stat().st_size,sha256=hashlib.sha256(path.read_bytes()).hexdigest())
        if path.suffix in ['.png','.gif','.ico']:
            with Image.open(path) as image:
                record.update(width=image.width,height=image.height,frames=getattr(image,'n_frames',1))
        files.append(record)
    manifest=dict(name='Vive',identity_version=4,asset_count=len(files),files=files,
                  source='Approved Golden Swing raster identity; hybrid SVG lockups with outlined lettering; native vector mini-icons; browser-composed GitHub assets',
                  renderer=json.loads((BRAND/'render-environment.json').read_text()))
    (BRAND/'brand-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
    archive=BRAND/'vive-brand-kit.zip'
    with zipfile.ZipFile(archive,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as output:
        entries=[(path,str(path.relative_to(BRAND))) for path in sorted(BRAND.rglob('*')) if path.is_file() and path!=archive]
        entries.extend((ROOT/name,name) for name in ('LICENSE','NOTICE'))
        for path,name in entries:
            info=zipfile.ZipInfo('vive-brand-kit/'+name,date_time=(2026,10,25,0,0,0))
            info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o644<<16
            output.writestr(info,path.read_bytes())
    (ASSETS/'vive-brand-kit.sha256').write_text(hashlib.sha256(archive.read_bytes()).hexdigest()+'  brand/vive-brand-kit.zip\n')
    shutil.copy2(BRAND/'brand-manifest.json',ROOT/'docs/vive/data/vive-brand-manifest.json')
    print(f'Validated {len(plan)} raster dimensions. Packaged {len(files)} assets; ZIP {archive.stat().st_size:,} bytes.')


if __name__=='__main__':main()
