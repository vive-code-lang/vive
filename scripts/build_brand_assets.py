#!/usr/bin/env python3
"""Generate portable Golden Swing lockups and a deterministic export plan."""
from functools import lru_cache
from html import escape
import json
from pathlib import Path
import shutil
from fontTools.ttLib import TTFont
from fontTools.varLib.instancer import instantiateVariableFont
from fontTools.pens.svgPathPen import SVGPathPen
from fontTools.pens.transformPen import TransformPen
from vive_brand import COLORS as C,mark,svg,MOTION

ROOT=Path(__file__).resolve().parents[1]
ASSETS=ROOT/'assets'
BRAND=ASSETS/'brand'
PLAN=[]
VOICE=json.loads((BRAND/'voice.json').read_text())


@lru_cache(maxsize=12)
def font(family='display',weight=650):
    filename='bricolage.woff2' if family=='display' else 'source-sans.woff2'
    face=TTFont(ASSETS/'fonts'/filename)
    if 'fvar' in face:
        location={axis.axisTag:max(axis.minValue,min(axis.maxValue,weight if axis.axisTag=='wght' else 72 if axis.axisTag=='opsz' else axis.defaultValue)) for axis in face['fvar'].axes}
        face=instantiateVariableFont(face,location,inplace=True)
    return face


def text(value,x,y,size,fill,weight=650,family='display',tracking=0,anchor='start',max_width=None):
    face=font(family,weight);glyphs=face.getGlyphSet();cmap=face.getBestCmap();upem=face['head'].unitsPerEm
    width=sum(glyphs[cmap[ord(ch)]].width for ch in value)/upem*size+max(0,len(value)-1)*tracking
    if max_width and width>max_width:
        size*=max_width/width;tracking*=max_width/width;width=max_width
    if anchor=='middle':x-=width/2
    elif anchor=='end':x-=width
    out=[];scale=size/upem
    for ch in value:
        glyph=glyphs[cmap[ord(ch)]]
        pen=SVGPathPen(glyphs,ntos=lambda n:format(n,'.2f').rstrip('0').rstrip('.') if n else '0')
        glyph.draw(TransformPen(pen,(scale,0,0,-scale,x,y)))
        path=pen.getCommands()
        if path:out.append(f'<path d="{path}"/>')
        x+=glyph.width*scale+tracking
    return f'<g fill="{fill}" aria-label="{escape(value,quote=True)}">'+''.join(out)+'</g>'


def save(relative,width,height,body,title,exports=None,description=None):
    path=BRAND/relative;path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(svg(width,height,body,title,description or 'Vive Golden Swing. Embedded raster mascot and portable outlined lettering.'))
    for destination,w,h in exports or []:
        PLAN.append(dict(source=str(path.relative_to(ASSETS)),destination=destination,width=w,height=h,title=title))
    return path


def colors(theme):
    return (C['paper'],C['ink'],C['red'],C['slate'],C['rule']) if theme=='light' else (C['night'],C['white'],C['coral'],'#b4cfbe','#426054')


def logo(kind,ink,accent):
    if kind=='mark':return 96,96,mark(12,12,72,ink,accent)
    if kind=='wordmark':return 200,96,text('vive',100,76,88,ink,tracking=-3.5,anchor='middle')
    if kind=='horizontal':return 288,96,mark(12,12,72,ink,accent)+text('vive',105,76,88,ink,tracking=-3.5)
    return 256,232,mark(83,16,90,ink,accent)+text('vive',128,201,100,ink,tracking=-4,anchor='middle')


def poster(width,height,theme='light',safe=None):
    bg,ink,accent,muted,rule=colors(theme)
    body=f'<rect width="{width}" height="{height}" fill="{bg}"/>'
    body+=f'<g opacity=".045">'+mark(width*.67,-height*.24,height*1.5,ink,ink)+'</g>'
    if safe:
        sw,sh=safe;sx=(width-sw)/2;cy=height/2
        body+=mark(sx+10,cy-sh*.23,sh*.46,ink,accent)
        body+=text('vive',sx+sh*.57,cy+sh*.13,sh*.5,ink,tracking=-sh*.019)
        body+=text(VOICE['headline'],sx+sw*.61,cy-sh*.07,sh*.145,ink,max_width=sw*.37)
        body+=text('Made for agents.',sx+sw*.61,cy+sh*.12,sh*.145,accent,max_width=sw*.37)
        body+=text(VOICE['signature'],sx+sw*.61,cy+sh*.30,sh*.052,muted,family='body',weight=450)
        return body
    if width/height>4:
        body+=mark(30,(height-95)/2,95,ink,accent)+text('vive',150,height*.66,95,ink,tracking=-4)
        body+=text(VOICE['headline'],width*.41,height*.49,height*.21,ink,max_width=width*.54)
        body+=text(VOICE['tagline'],width*.413,height*.69,height*.09,muted,family='body',weight=450)
        return body
    margin=width*.055
    body+=f'<path d="M{margin} {height*.12}H{width-margin}M{margin} {height*.875}H{width-margin}" stroke="{rule}"/>'
    body+=text('vive',margin,height*.255,height*.20,ink,tracking=-height*.008)
    body+=text(VOICE['headline_lines'][0],margin,height*.475,height*.145,ink,tracking=-height*.006,max_width=width*.63)
    body+=text(VOICE['headline_lines'][1],margin,height*.655,height*.145,accent,tracking=-height*.006,max_width=width*.63)
    body+=text(VOICE['tagline'],margin+2,height*.765,height*.043,muted,family='body',weight=450,max_width=width*.62)
    body+=text('vive-code-lang/vive',margin,height*.938,height*.026,muted,family='body',weight=550,max_width=width*.86)
    body+=mark(width*.59,height*.13,height*.74,ink,accent)
    return body


def main():
    BRAND.mkdir(parents=True,exist_ok=True)
    # A native vector placard: legible outlined lettering, Yuzu colors, no raster text.
    sign=f'<rect x="5" y="5" width="630" height="210" rx="18" fill="{C["gold"]}" stroke="{C["ink"]}" stroke-width="6"/>'
    sign+=f'<path d="M18 33H622M18 187H622" stroke="{C["ink"]}" stroke-width="2" opacity=".28"/>'
    sign+=f'<path d="M56 63L92 127H20Z" fill="none" stroke="{C["ink"]}" stroke-width="5" stroke-linejoin="round"/><path d="M56 84V102" stroke="{C["ink"]}" stroke-width="6" stroke-linecap="round"/><circle cx="56" cy="114" r="3.5" fill="{C["ink"]}"/>'
    for x in [23,617]:
        for y in [21,199]:sign+=f'<circle cx="{x}" cy="{y}" r="4" fill="{C["ink"]}"/>'
    sign+=text(VOICE['readme_sign']['headline'][0],110,83,37,C['ink'],weight=700,max_width=500)
    sign+=text(VOICE['readme_sign']['headline'][1],110,126,40,C['ink'],weight=700,max_width=500)
    sign+=text(VOICE['readme_sign']['subline'],110,163,24,C['ink'],family='body',weight=550,max_width=490)
    save('readme/humans-sign.svg',640,220,sign,' '.join(VOICE['readme_sign']['headline'])+' '+VOICE['readme_sign']['subline'],[('brand/readme/humans-sign.png',640,220)],'A playful citrus-gold warning placard for Vive. Authored vector artwork and outlined lettering.')
    variants={'light':(C['ink'],C['red']),'dark':(C['white'],C['coral']),'mono-ink':(C['ink'],C['ink']),'mono-paper':(C['white'],C['white']),'brand':(C['red'],C['red'])}
    for variant,(ink,accent) in variants.items():
        for kind in ['mark','wordmark','horizontal','stacked']:
            w,h,body=logo(kind,ink,accent)
            base_w,base_h=(64,64) if kind=='mark' else (w,h)
            outputs=[(f'brand/logo/{kind}-{variant}@{scale}x.png',base_w*scale,base_h*scale) for scale in [1,2,3]]
            save(f'logo/{kind}-{variant}.svg',w,h,body,f'Vive {kind}, {variant}',outputs)
    adaptive='<style>:root{--vive-ink:#193733;--vive-accent:#f6ad39}@media(prefers-color-scheme:dark){:root{--vive-ink:#fff5dd;--vive-accent:#f6ad39}}</style>'
    save('logo/vive.svg',96,96,adaptive+mark(12,12,72,'var(--vive-ink)','var(--vive-accent)'), 'Vive adaptive mark')
    save('icons/favicon.svg',64,64,adaptive+mark(5,5,54,'var(--vive-ink)','var(--vive-accent)',micro=True),'Vive favicon')
    for size in [16,32,48]:
        save(f'icons/favicon-{size}.svg',64,64,f'<rect width="64" height="64" rx="12" fill="{C["paper"]}"/>'+mark(5,5,54,C['ink'],C['red'],micro=True),'Vive favicon',[(f'brand/icons/favicon-{size}.png',size,size)])
    for filename,size,theme,inset in [('apple-touch-icon',180,'light',.18),('icon-192',192,'dark',.18),('icon-512',512,'dark',.18),('maskable-512',512,'dark',.24),('mstile-150x150',150,'light',.18)]:
        bg,ink,accent,_,_=colors(theme)
        body=f'<rect width="{size}" height="{size}" fill="{bg}"/>'+mark(size*inset,size*inset,size*(1-2*inset),ink,accent)
        save(f'icons/{filename}.svg',size,size,body,f'Vive {filename}',[(f'brand/icons/{filename}.png',size,size)])
    save('icons/safari-pinned-tab.svg',64,64,mark(0,0,64,C['ink'],C['ink'],micro=True),'Vive pinned tab')
    for theme in ['light','dark']:
        bg,ink,accent,_,_=colors(theme)
        save(f'animations/vive-mark-{theme}.svg',256,256,MOTION+f'<rect width="256" height="256" fill="{bg}"/>'+mark(32,32,192,ink,accent),f'Vive animated mark, {theme}')
        save(f'readme/vive-readme-{theme}.svg',1600,600,poster(1600,600,theme),f'Vive README, {theme}',[(f'brand/readme/vive-readme-{theme}.png',1600,600)])
        save(f'share/og-{theme}.svg',1200,630,poster(1200,630,theme),f'Vive social preview, {theme}',[(f'brand/share/og-{theme}.png',1200,630)])
    platforms={'github':1000,'x':400,'facebook':1080,'linkedin':300,'discord':512,'youtube':800,'instagram':1080}
    for platform,size in platforms.items():
        for theme in ['light','dark']:
            bg,ink,accent,_,_=colors(theme)
            for shape in ['square','circle']:
                backdrop=f'<rect width="{size}" height="{size}" fill="{bg}"/>' if shape=='square' else f'<circle cx="{size/2}" cy="{size/2}" r="{size/2}" fill="{bg}"/>'
                body=backdrop+mark(size*.20,size*.20,size*.60,ink,accent)
                save(f'social/{platform}/avatar-{shape}-{theme}.svg',size,size,body,f'Vive {platform} {shape} avatar',[(f'brand/social/{platform}/avatar-{shape}-{theme}.png',size,size)])
    banners=[('github','repository-preview',1280,640,None),('x','header',1500,500,None),('facebook','cover',1640,856,(820,312)),('linkedin','company-cover',1128,191,None),('linkedin','personal-cover',1584,396,None),('discord','invite-banner',960,540,None),('youtube','channel-banner',2048,1152,(1235,338))]
    for platform,name,w,h,safe in banners:
        for theme in ['light','dark']:
            save(f'social/{platform}/{name}-{theme}.svg',w,h,poster(w,h,theme,safe),f'Vive {platform} {name}',[(f'brand/social/{platform}/{name}-{theme}.png',w,h)])
    pattern=f'<defs><pattern id="weave" width="160" height="160" patternUnits="userSpaceOnUse">{mark(32,32,96,C["ink"],C["red"])}</pattern></defs><rect width="1600" height="600" fill="{C["paper"]}"/><rect width="1600" height="600" fill="url(#weave)" opacity=".055"/>'
    save('patterns/source-weave.svg',1600,600,pattern,'Vive source weave')
    body=f'<rect width="1200" height="320" fill="{C["paper"]}"/>'
    for x,label in [(64,'Source'),(475,'Checked'),(920,'Artifact')]:
        body+=text(label,x,275,24,C['slate'],family='body',weight=550)
    for i,width in enumerate([230,190,150,110]):body+=f'<path d="M64 {70+i*35}h{width}" stroke="{C["ink"]}" stroke-width="8"/>'
    body+=f'<path d="M340 140h100m-18-18 18 18-18 18M680 140h170m-18-18 18 18-18 18" fill="none" stroke="{C["slate"]}" stroke-width="2"/>'
    body+=mark(487,55,170,C['ink'],C['red'])+f'<rect x="925" y="90" width="130" height="100" rx="4" fill="none" stroke="{C["ink"]}" stroke-width="2"/>'+text('vive',990,157,40,C['ink'],tracking=-1.8,anchor='middle')
    save('illustrations/compiler-path.svg',1200,320,body,'Vive source, checked subset, artifact', [('brand/illustrations/compiler-path.png',1200,320)])
    missing=f'<path d="M60 150h130m65 0h130" stroke="{C["rule"]}" stroke-width="2" stroke-dasharray="5 7"/>'+mark(145,20,230,C['ink'],C['red'])
    save('illustrations/missing-route.svg',520,300,missing,'Vive missing route')
    missing_dark=f'<path d="M60 150h130m65 0h130" stroke="#b4cfbe" stroke-width="2" stroke-dasharray="5 7"/>'+mark(145,20,230,C['white'],C['coral'])
    save('illustrations/missing-route-dark.svg',520,300,missing_dark,'Vive missing route, dark')
    # The identity board is an actual overview of the same vector masters.
    board=f'<rect width="1600" height="1100" fill="{C["night"]}"/><rect x="32" y="32" width="1536" height="1036" fill="{C["paper"]}"/>'
    board+=text('vive',78,170,150,C['ink'],tracking=-6)+text('GOLDEN SWING',1510,95,18,C['slate'],family='body',weight=550,anchor='end')
    board+=text('A little citrus. A lot of soul.',77,232,39,C['ink'])
    board+=f'<path d="M76 275h1448M76 710h1448M795 310v360" stroke="{C["rule"]}"/>'
    board+=mark(205,330,300,C['ink'],C['red'])
    board+=f'<rect x="835" y="315" width="680" height="350" fill="{C["night"]}"/>'+mark(870,365,220,C['white'],C['coral'])
    board+=text('vive',1130,505,130,C['white'],tracking=-5)+text(VOICE['headline'],1134,557,23,C['white'],family='body',weight=450)+text('Made for agents.',1134,591,23,C['coral'],family='body',weight=550)
    for i,(name,color) in enumerate([('Cream',C['paper']),('Forest',C['ink']),('Citrus',C['gold']),('Jade',C['jade']),('Night',C['night'])]):
        x=76+i*294
        board+=f'<rect x="{x}" y="760" width="254" height="83" fill="{color}" stroke="{C["rule"]}"/>'+text(name,x,882,22,C['ink'],family='body',weight=550)+text(color.upper(),x,912,17,C['slate'],family='body',weight=450)
    board+=text('LINKED YUZUS / MADE TO JIVE',77,1008,18,C['slate'],family='body',weight=550)+text('Vive language research',1517,1008,18,C['slate'],family='body',weight=450,anchor='end')
    save('vive-brand-board.svg',1600,1100,board,'Vive identity overview', [('brand/vive-brand-board.png',1600,1100)])
    (BRAND/'render-plan.json').write_text(json.dumps(PLAN,indent=2)+'\n')
    (BRAND/'licenses').mkdir(exist_ok=True)
    for path in (ASSETS/'fonts').glob('*OFL.txt'):shutil.copy2(path,BRAND/'licenses'/path.name)
    manifest=dict(name='Vive',short_name='Vive',start_url='/',scope='/',display='standalone',background_color=C['night'],theme_color=C['night'],icons=[{'src':'icon-192.png','sizes':'192x192','type':'image/png'},{'src':'icon-512.png','sizes':'512x512','type':'image/png'},{'src':'maskable-512.png','sizes':'512x512','type':'image/png','purpose':'maskable'}])
    (BRAND/'icons/site.webmanifest').write_text(json.dumps(manifest,indent=2)+'\n')
    (BRAND/'icons/browserconfig.xml').write_text(f'<?xml version="1.0"?><browserconfig><msapplication><tile><square150x150logo src="mstile-150x150.png"/><TileColor>{C["paper"]}</TileColor></tile></msapplication></browserconfig>\n')
    print(f'Generated {len(list(BRAND.rglob("*.svg")))} portable SVG masters; {len(PLAN)} PNG exports planned.')


if __name__=='__main__':main()
