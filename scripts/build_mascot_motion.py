"""Generate self-contained animated SVG compositions around unchanged mascot PNGs."""
import base64
import hashlib
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
ASSETS=ROOT/'assets/brand'
MOTION='''@keyframes vive-sway{0%,100%{transform:translate(0,0) rotate(0deg)}25%{transform:translate(-4px,-8px) rotate(-5deg)}65%{transform:translate(4px,-4px) rotate(4deg)}}
.character{transform-origin:240px 400px;animation:vive-sway 2s ease-in-out infinite}
@media(prefers-reduced-motion:reduce){.character{animation:none!important}}'''


def concepts(assets=ASSETS):
    return [dict(row,source=assets/'mascot'/f'{row["id"]}.png')
            for row in json.loads((assets/'mascot/styles.json').read_text())]


def record_exports(assets=ASSETS):
    generated=assets/'generated/motion'
    rows=[dict(path=str(p.relative_to(assets)),bytes=p.stat().st_size,sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for p in sorted(generated.glob('*')) if p.is_file()]
    (assets/'generated/motion-manifest.json').write_text(json.dumps(dict(scope='Generated composition assets; original mascot artwork is unchanged',motion='2 second whole-character sway/step composition; not articulated character rigging',reduced_motion='SVG disables motion under prefers-reduced-motion; GIF/WebM are opt-in downloads',files=rows),indent=2)+'\n')


def build_motion(assets=ASSETS):
    generated=assets/'generated/motion';generated.mkdir(parents=True,exist_ok=True)
    for c in concepts(assets):
        data=base64.b64encode(c['source'].read_bytes()).decode()
        svg=f'''<svg xmlns="http://www.w3.org/2000/svg" width="480" height="480" viewBox="0 0 480 480" role="img" aria-labelledby="title"><title id="title">{c['name']} / Vive animated mascot concept</title><style>{MOTION}</style><g class="character"><image x="52" y="40" width="376" height="376" href="data:image/png;base64,{data}"/></g></svg>'''
        (generated/f'{c["id"]}.svg').write_text(svg)
    palette=json.loads((assets/'theme.json').read_text())
    css=[]
    (assets/'generated/themes-yuzu.json').write_text(json.dumps(palette,indent=2)+'\n')
    for scheme in ['light','dark']:
        css.append(f'[data-vive-palette="yuzu"][data-vive-scheme="{scheme}"]'+'{'+''.join('--vive-'+role.replace('_','-')+':'+value+';' for role,value in palette[scheme].items())+'}')
    (assets/'generated/themes.css').write_text('\n'.join(css)+'\n')
    record_exports(assets)


if __name__=='__main__':build_motion()
