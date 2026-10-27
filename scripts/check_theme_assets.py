#!/usr/bin/env python3
"""Check retired UI colors, exported canvas pixels and brand manifest hashes."""
import json,hashlib,re
from pathlib import Path
from PIL import Image
ROOT=Path(__file__).resolve().parents[1]
import os
os.chdir(ROOT)
root=Path('.'); theme=json.loads(Path('assets/brand/theme.json').read_text())
old=re.compile(r'#(?:193733|142b26|1b3c34|fff5dd|b4cfbe|47665b|216452|426054|d2dcc5|f4be59|edf0d8|24483e|18372f)\b',re.I)
paths=list(Path('assets').glob('*.css'))+list(Path('assets').glob('*.js'))+list(Path('assets/spec').glob('*.css'))+list(Path('assets/spec').glob('*.svg'))+list(Path('assets/brand').rglob('*.svg'))
fail=[]
for p in paths:
 if 'mascot' in p.parts:continue # Approved illustration detail is separate from UI.
 if old.search(p.read_text()):fail.append(str(p))
assert not fail,fail
lock=json.loads(Path('assets/brand/identity-lock.json').read_text());assert lock['theme_sha256']==hashlib.sha256(Path('assets/brand/theme.json').read_bytes()).hexdigest()
checks=[]
for mode in ['light','dark']:
 files=list(Path('assets/brand/social').rglob(f'*-{mode}.png'))+list(Path('assets/brand/supporting').rglob(f'*-{mode}.png'))+list(Path('assets/brand/share').glob(f'*-{mode}.png'))+list(Path('assets/brand/readme').glob(f'*-{mode}.png'))+list(Path('assets/brand/readme').glob(f'*-{mode}.gif'))
 for p in files:
  target=tuple(bytes.fromhex(theme[mode]['canvas'][1:]));im=Image.open(p)
  if 'circle' in p.name:assert im.convert('RGBA').getpixel((0,0))[3]==0;continue
  for i in range(getattr(im,'n_frames',1)):
   im.seek(i);pixel=im.convert('RGB').getpixel((0,0));assert max(abs(a-b) for a,b in zip(target,pixel))<=6,(str(p),i,target,pixel)
  checks.append(dict(path=str(p),frames=getattr(im,'n_frames',1),canvas=theme[mode]['canvas']))
for manifest in ['assets/brand/brand-manifest.json','docs/vive/data/vive-brand-manifest.json']:
 r=json.loads(Path(manifest).read_text())
 for item in r['files']:
  p=Path('assets/brand')/item['path'];assert p.exists(),str(p)
  assert hashlib.sha256(p.read_bytes()).hexdigest()==item['sha256'],str(p)
report=dict(theme=theme['name'],ui_sources_checked=len(paths),art_backgrounds=checks,manifest_files=len(r['files']),scope='Known retired UI hex values absent; exported canvas pixels checked on each GIF frame; production manifest hashes match. Approved mascot natural colors are retained. Not a full perceptual or accessibility audit.')
Path('docs/vive/results/theme-assets.json').write_text(json.dumps(report,indent=2)+'\n')
print(len(paths),'UI source/diagram files;',len(checks),'image backgrounds; all GIF frames; manifests verified')
