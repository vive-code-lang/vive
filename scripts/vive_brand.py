"""Shared, authored Vive geometry. No runtime font or image service is required."""
from html import escape

COLORS={'ink':'#172b40','paper':'#f2f6fa','night':'#111e2b','white':'#e8eff6','slate':'#52677b','rule':'#cbd8e3','red':'#b83b29','coral':'#ff9d88'}
LEFT=['M8 12H23L28.45 25H13.44Z',
      'M14.69 28H29.71L34.32 39H19.30Z',
      'M20.55 42H35.58L36 43L28.5 61Z']
RIGHT='M49 12H64L43 61H28.5L36 43Z'


def mark(x=0,y=0,size=72,ink=None,accent=None,micro=False,classes=False):
    ink=ink or 'currentColor';accent=accent or 'var(--accent)'
    source=['M8 12H23L36 43L28.5 61Z'] if micro else LEFT
    paths=''.join(f'<path class="vive-source vive-source-{i}" fill="{ink}" d="{d}"/>' for i,d in enumerate(source))
    paths+=f'<path class="vive-target" fill="{accent}" d="{RIGHT}"/>'
    return f'<g transform="translate({x} {y}) scale({size/72})">{paths}</g>'


def inline_mark():
    return '<svg class="vive-mark" width="36" height="36" viewBox="0 0 72 72" aria-hidden="true">'+mark()+'</svg>'


def svg(width,height,body,title,description='Vive language identity. Authored vector geometry.'):
    return f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" viewBox="0 0 {width} {height}" role="img" aria-labelledby="title desc"><title id="title">{escape(title)}</title><desc id="desc">{escape(description)}</desc>{body}</svg>\n'


MOTION='''<style>
.vive-source{animation:vive-source .62s cubic-bezier(.22,1,.36,1) both;transform-box:fill-box;transform-origin:center}
.vive-source-1{animation-delay:.09s}.vive-source-2{animation-delay:.18s}
.vive-target{animation:vive-target .72s .12s cubic-bezier(.22,1,.36,1) both;transform-box:fill-box;transform-origin:center bottom}
@keyframes vive-source{from{opacity:0;transform:translate(-5px,-7px)}to{opacity:1;transform:translate(0,0)}}
@keyframes vive-target{from{opacity:0;transform:scaleY(.74)}to{opacity:1;transform:scaleY(1)}}
@media(prefers-reduced-motion:reduce){.vive-source,.vive-target{animation:none!important}}
</style>'''
