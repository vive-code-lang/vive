"""Golden Swing identity: embedded illustration and outlined lettering."""
import base64
from functools import lru_cache
from hashlib import sha256
from html import escape
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
from build_theme import THEME
LIGHT, DARK = THEME['light'], THEME['dark']
# Compatibility names for the existing illustration generators; values have one source.
COLORS = {'ink': LIGHT['text'], 'paper': LIGHT['canvas'], 'night': DARK['canvas'],
          'white': DARK['text'], 'slate': LIGHT['muted'], 'rule': LIGHT['line'],
          'red': LIGHT['accent'], 'coral': DARK['accent'], 'gold': LIGHT['primary'],
          'jade': LIGHT['secondary']}



@lru_cache(maxsize=1)
def image_data():
    return base64.b64encode((ROOT/'assets/brand/mascot/golden-swing-mark.png').read_bytes()).decode()


def mark(x=0,y=0,size=72,ink=None,accent=None,micro=False,classes=False):
    ink=ink or COLORS['ink'];accent=accent or COLORS['gold']
    if micro:
        source=(ROOT/'assets/brand/mascot/mini-icon.svg').read_text()
        body=source[source.index('</title>')+8:source.rindex('</svg>')]
        if ink==accent:body=monochrome(body,ink)
        return f'<g transform="translate({x} {y}) scale({size/64})">{body}</g>'
    image=f'<image width="72" height="72" href="data:image/png;base64,{image_data()}"/>'
    if ink==accent:image=monochrome(image,ink)
    return f'<g class="vive-duo" transform="translate({x} {y}) scale({size/72})">{image}</g>'


def monochrome(body,ink):
    ident='vive-ink-'+sha256(ink.encode()).hexdigest()[:8]
    return f'<defs><filter id="{ident}" color-interpolation-filters="sRGB"><feFlood flood-color="{ink}"/><feComposite in2="SourceAlpha" operator="in"/></filter></defs><g filter="url(#{ident})">{body}</g>'


def inline_mark():
    return '<svg class="vive-mark" width="36" height="36" viewBox="0 0 72 72" aria-hidden="true">'+mark()+'</svg>'


def svg(width,height,body,title,description='Vive Golden Swing. Embedded raster mascot with portable outlined lettering.'):
    return f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" viewBox="0 0 {width} {height}" role="img" aria-labelledby="title desc"><title id="title">{escape(title)}</title><desc id="desc">{escape(description)}</desc>{body}</svg>\n'


MOTION='''<style>
.vive-duo{animation:vive-hello 1.1s cubic-bezier(.22,1,.36,1) both;transform-box:fill-box;transform-origin:center bottom}
@keyframes vive-hello{0%{opacity:0;translate:0 10px;rotate:-5deg}55%{opacity:1;translate:0 -4px;rotate:3deg}100%{opacity:1;translate:0 0;rotate:0deg}}
@media(prefers-reduced-motion:reduce){.vive-duo{animation:none!important}}
</style>'''
