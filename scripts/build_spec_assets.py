#!/usr/bin/env python3
"""Author small reference diagrams and conceptual GIFs; no compiler run is depicted."""
from pathlib import Path
import html
from io import BytesIO
from build_theme import THEME

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'assets/spec'


def svg(title, description, body, height=300):
    t = THEME['light']
    return f'''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1000 {height}" role="img" aria-labelledby="title desc">
<title id="title">{html.escape(title)}</title><desc id="desc">{html.escape(description)}</desc>
<style>text{{font-family:sans-serif}}.canvas{{fill:{t['surface']}}}.panel{{fill:{t['wash']};stroke:{t['line']}}}.ink{{fill:{t['text']}}}.muted{{fill:{t['muted']}}}.accent{{fill:{t['primary']}}}.edge{{stroke:{t['muted']};fill:none;stroke-width:2}}</style>
<rect class="canvas" width="1000" height="{height}" rx="12"/>{body}</svg>\n'''


def box(x, y, width, title, subtitle):
    return f'<rect class="panel" x="{x}" y="{y}" width="{width}" height="82" rx="6"/><text class="ink" x="{x+18}" y="{y+34}" font-size="23" font-weight="600">{title}</text><text class="muted" x="{x+18}" y="{y+60}" font-size="14">{subtitle}</text>'


def line(x1, y1, x2, y2):
    return f'<path class="edge" d="M{x1} {y1} L{x2} {y2}"/><path class="edge" d="M{x2-7} {y2-5} L{x2} {y2} L{x2-7} {y2+5}"/>'


def build():
    from PIL import Image, ImageDraw, ImageFont
    OUT.mkdir(parents=True, exist_ok=True)
    body = '<text class="muted" x="32" y="34" font-size="14">ONE LANGUAGE CONTRACT / DISTINCT IMPLEMENTATION OBLIGATIONS</text>'
    for x, title, subtitle in [(32,'Surface','syntax and meaning'),(282,'Core admission','profiles and library laws')]:
        body += box(x,98,220,title,subtitle)
    body += line(252,139,282,139)
    body += '<path class="edge" d="M502 139 H550 V81 H592 M550 139 V199 H592"/>'
    body += box(592,40,365,'Modeled execution','safety under stated library laws')
    body += box(592,158,365,'Native / host','rendering and adapter evidence')
    body += '<text class="muted" x="32" y="281" font-size="17">Source meaning must survive elaboration. Admission applies to the selected Core profile.</text><text class="muted" x="32" y="310" font-size="17">Native rendering and external completion keep their separate evidence boundaries.</text>'
    (OUT/'layers.svg').write_text(svg('Surface and Core obligations','Admission branches into modeled execution and separately validated native/host rendering.',body,338))
    body = box(32,100,190,'Request','one accountable owner')+box(330,25,250,'Applied','receipt / declared duty')+box(330,125,250,'Refused','original request returned')+box(330,225,250,'Unknown','owned pending recovery')
    body += '<path class="edge" d="M222 141 H274 V66 H330 M274 141 V166 H330 M274 141 V266 H330"/>'
    body += '<text class="ink" x="640" y="116" font-size="24" font-weight="600">No disappearing duty.</text><text class="muted" x="640" y="151" font-size="17">Timeout is not settlement.</text><text class="muted" x="640" y="181" font-size="17">Cancel acknowledgement is not</text><text class="muted" x="640" y="207" font-size="17">automatically target quiescence.</text>'
    (OUT/'obligations.svg').write_text(svg('Responsibility on every outcome','Applied returns its receipt, refused returns the request, unknown retains a pending owner.',body,335))
    body = ''
    for x, title, subtitle in [(32,'Resolve','names and profiles'),(275,'Infer','contexts and outcomes'),(518,'Admit','graph and host entry'),(761,'Execute','model / native limits')]:
        body += box(x,72,207,title,subtitle)
    for x in (239,482,725): body += line(x,113,x+36,113)
    body += '<text class="muted" x="32" y="205" font-size="17">Core acceptance does not by itself establish the meaning of a Surface program.</text><text class="muted" x="32" y="234" font-size="17">Every connector preserves custody, access, failure edges and source locations.</text>'
    (OUT/'admission.svg').write_text(svg('Admission phases','Resolution, inference, exact graph/host admission and execution each have their own obligations.',body,269))
    from fontTools.ttLib import TTFont
    face = TTFont(ROOT/'assets/fonts/source-sans.woff2')
    face.flavor = None
    font_data = BytesIO()
    face.save(font_data)
    font = ImageFont.truetype(BytesIO(font_data.getvalue()), 26)
    small = ImageFont.truetype(BytesIO(font_data.getvalue()), 18)
    palettes = {mode:tuple(THEME[mode][role] for role in ('surface','text','muted','wash','line')) for mode in ('light','dark')}
    for theme,(canvas,ink,muted,panel,border) in palettes.items():
        frames=[]
        labels=['Surface','Elaborate','Core','Admit','Execute']
        for frame in range(48):
            image=Image.new('RGB',(1000,242),canvas);draw=ImageDraw.Draw(image)
            draw.text((30,22),'INTENT TO EXECUTION',font=small,fill=muted)
            for i,label in enumerate(labels):
                x=30+i*196
                draw.rounded_rectangle((x,68,x+157,142),6,fill=panel,outline=border,width=1)
                draw.text((x+78,105),label,font=font,fill=ink,anchor='mm')
                if i<4:draw.line((x+159,105,x+192,105),fill=muted,width=2)
            phase=frame/47
            x=45+phase*880
            draw.ellipse((x-6,159,x+6,171),fill=THEME[theme]['primary'])
            draw.text((30,204),'Conceptual pipeline. Not a recording of an implemented Surface compiler.',font=small,fill=muted)
            frames.append(image)
        poster=frames[0]
        name='lowering' if theme=='light' else 'lowering-dark'
        poster.save(OUT/(name+'.png'),optimize=True)
        frames[0].save(OUT/(name+'.gif'),save_all=True,append_images=frames[1:],duration=80,loop=0,optimize=True)
    print('Built three SVG diagrams and light/dark conceptual GIFs with static posters.')


if __name__ == '__main__':
    build()
