"""Generate self-contained animated SVG compositions around unchanged mascot PNGs."""
import base64
import hashlib
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
ASSETS=ROOT/'assets/mascots'
MOTION='''@keyframes vive-sway{0%,100%{transform:translate(0,0) rotate(0deg)}25%{transform:translate(-4px,-8px) rotate(-5deg)}65%{transform:translate(4px,-4px) rotate(4deg)}}
.character{transform-origin:240px 400px;animation:vive-sway 2s ease-in-out infinite}
@media(prefers-reduced-motion:reduce){.character{animation:none!important}}'''


def concepts():
    result=[]
    for directory in ['round-01','round-02','round-03']:
        path=ASSETS/directory/'concepts.json'
        if not path.exists():continue
        for row in json.loads(path.read_text()):
            result.append(dict(row,source=ASSETS/directory/'originals'/f'{row["id"]}.png'))
    return result


def record_exports():
    generated=ASSETS/'generated/motion'
    rows=[dict(path=str(p.relative_to(ASSETS)),bytes=p.stat().st_size,sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for p in sorted(generated.glob('*')) if p.is_file()]
    (ASSETS/'generated/motion-manifest.json').write_text(json.dumps(dict(scope='Generated composition assets; original mascot artwork is unchanged',motion='2 second whole-character sway/step composition; not articulated character rigging',reduced_motion='SVG disables motion under prefers-reduced-motion; GIF/WebM are opt-in downloads',files=rows),indent=2)+'\n')


def build_motion():
    generated=ASSETS/'generated/motion';generated.mkdir(parents=True,exist_ok=True)
    for c in concepts():
        data=base64.b64encode(c['source'].read_bytes()).decode()
        svg=f'''<svg xmlns="http://www.w3.org/2000/svg" width="480" height="480" viewBox="0 0 480 480" role="img" aria-labelledby="title"><title id="title">{c['name']} / Vive animated mascot concept</title><style>{MOTION}</style><g class="character"><image x="52" y="40" width="376" height="376" href="data:image/png;base64,{data}"/></g></svg>'''
        (generated/f'{c["id"]}.svg').write_text(svg)
    themes=json.loads((ASSETS/'themes.json').read_text())
    css=[]
    for key,palette in themes['palettes'].items():
        (ASSETS/f'generated/themes-{key}.json').write_text(json.dumps(palette,indent=2)+'\n')
        for scheme,roles in [(k,palette[k]) for k in ['light','dark']]:
            css.append(f'[data-vive-palette="{key}"][data-vive-scheme="{scheme}"]'+'{'+''.join('--vive-'+role.replace('_','-')+':'+value+';' for role,value in roles.items())+'}')
    (ASSETS/'generated/themes.css').write_text('\n'.join(css)+'\n')
    record_exports()


if __name__=='__main__':build_motion()
