#!/usr/bin/env python3
"""Package and validate the Vive identity exports; keep old assets archived."""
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
    aliases={'logo.svg':'logo/vive.svg','hero.svg':'readme/vive-readme-light.svg','readme-hero.png':'readme/vive-readme-light.png',
             'github-preview.png':'social/github/repository-preview-dark.png','share.png':'share/og-dark.png','apple-touch-icon.png':'icons/apple-touch-icon.png',
             'favicon.svg':'icons/favicon.svg','favicon.ico':'icons/favicon.ico'}
    for theme in ['light','dark']:
        for scale in [1,2,3]:aliases[f'logo-{theme}@{scale}x.png']=f'logo/mark-{theme}@{scale}x.png'
    for target,source in aliases.items():shutil.copy2(BRAND/source,ASSETS/target)
    (BRAND/'README.md').write_text('''# Vive identity kit

Vive is the language name. Set the wordmark in lowercase `vive`; use `Vive` in prose and `.vive` for source files.

The split V combines three source strokes with one continuous artifact path. Keep its geometry and proportions intact. Minimum icon size: 24px for the split mark; use the simplified favicon below that. Clearspace: at least one arm width on every side. Do not stretch, rotate, recolor outside the supplied palette, or add shadows/gradients.

## Contents

- `logo/`: mark, wordmark, horizontal and stacked lockups, five color variants; outlined SVG plus transparent PNG @1x/@2x/@3x.
- `icons/`: adaptive SVG favicon, true multi-size ICO (16/32/48), Apple touch, PWA 192/512, maskable 512, Safari mask and Windows tile/config. The manifest supplies install metadata; it does not claim a service worker or offline application cache.
- `social/`: GitHub, X, Facebook, LinkedIn, Discord, YouTube and Instagram square/circular avatars; light/dark banners at platform dimensions. Facebook and YouTube essential content stays within the stated safe areas.
- `readme/` and `share/`: 1600x600 README covers and 1200x630 Open Graph images in both themes.
- `animations/`: SVG/GIF mark motion and a GIF walkthrough made from actual `./vive` command output. Playback timing is edited; it is not a compiler-speed benchmark. SVG respects reduced motion. A static CLI poster is included.
- `patterns/` and `illustrations/`: source weave, compiler path and missing-route art.
- `vive-brand-board.svg/png`: identity overview, generated from the same master geometry and outlined lettering.
- `licenses/`: the bundled font licenses. SVG lettering is outlined and needs no font installation.

## Palette and type

Paper #F2F6FA; ink #172B40; vermilion #B83B29; night #111E2B; night paper #E8EFF6; coral #FF9D88. Use the theme-specific files rather than automatic color inversion.

Bricolage Grotesque: wordmark/display. Source Sans 3: reading text. Source Code Pro: code. Font files and OFL licenses live in the repository's `assets/fonts` directory.

## Regenerate

Install `requirements-brand.txt`, then run `.venv/bin/python scripts/build_brand_assets.py`, `node scripts/render_assets.cjs`, and `.venv/bin/python scripts/finalize_brand_assets.py`. The browser exporter accepts `PLAYWRIGHT_MODULE` and `CHROMIUM_PATH` for the locally installed Playwright/browser. Exact renderer information is in `render-environment.json`.

`brand-manifest.json` inventories each exported file, dimensions, bytes and SHA-256. The ZIP includes the masters, exports, guidelines, licenses and manifest. Vive is the sole canonical name. Recorded labels and repository paths have been normalized without changing measured values. Mascot directions are under review; the approved direction will replace superseded assets.
''')
    files=[]
    for path in sorted(BRAND.rglob('*')):
        if not path.is_file() or path.name in ['brand-manifest.json','vive-brand-kit.zip']:continue
        record=dict(path=str(path.relative_to(BRAND)),bytes=path.stat().st_size,sha256=hashlib.sha256(path.read_bytes()).hexdigest())
        if path.suffix in ['.png','.gif','.ico']:
            with Image.open(path) as image:
                record.update(width=image.width,height=image.height,frames=getattr(image,'n_frames',1))
        files.append(record)
    manifest=dict(name='Vive',identity_version=1,asset_count=len(files),files=files,
                  source='Authored vector masters; portable outlined typography; browser-rendered raster exports',
                  renderer=json.loads((BRAND/'render-environment.json').read_text()))
    (BRAND/'brand-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
    archive=BRAND/'vive-brand-kit.zip'
    with zipfile.ZipFile(archive,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as output:
        for path in sorted(BRAND.rglob('*')):
            if not path.is_file() or path==archive:continue
            info=zipfile.ZipInfo('vive-brand-kit/'+str(path.relative_to(BRAND)),date_time=(2026,10,25,0,0,0))
            info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o644<<16
            output.writestr(info,path.read_bytes())
    (ASSETS/'vive-brand-kit.sha256').write_text(hashlib.sha256(archive.read_bytes()).hexdigest()+'  brand/vive-brand-kit.zip\n')
    shutil.copy2(BRAND/'brand-manifest.json',ROOT/'docs/vive/data/vive-brand-manifest.json')
    print(f'Validated {len(plan)} raster dimensions. Packaged {len(files)} assets; ZIP {archive.stat().st_size:,} bytes.')


if __name__=='__main__':main()
