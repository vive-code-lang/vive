#!/usr/bin/env python3
"""Check generated local paths, anchor references, and selected palette contrast."""
from html.parser import HTMLParser
import json
from pathlib import Path
from urllib.parse import unquote, urlsplit
from build_theme import THEME, build as check_theme

ROOT=Path(__file__).resolve().parents[1]
SITE=ROOT/'site'


class Page(HTMLParser):
    def __init__(self,text):
        super().__init__();self.ids=set();self.links=[];self.feed(text)

    def handle_starttag(self,tag,attrs):
        values=dict(attrs)
        if 'id' in values:self.ids.add(values['id'])
        for attribute in ('href','src'):
            if attribute in values:self.links.append(values[attribute])


def main():
    pages={p:Page(p.read_text()) for p in SITE.rglob('*.html')}
    if not pages:
        raise ValueError('Build the local site before checking its links')
    count=0
    for source,page in pages.items():
        for link in page.links:
            parsed=urlsplit(link)
            if parsed.scheme or parsed.netloc:continue
            target=((SITE/parsed.path.lstrip('/')) if parsed.path.startswith('/') else (source.parent/parsed.path)) if parsed.path else source
            target=Path(unquote(str(target))).resolve()
            assert target.is_relative_to(SITE.resolve()),(source,link)
            assert target.exists(),(source,link)
            if parsed.fragment and target in pages:
                assert unquote(parsed.fragment) in pages[target].ids,(source,link)
            count+=1
    def luminance(color):
        rgb=[int(color[i:i+2],16)/255 for i in (1,3,5)]
        rgb=[v/12.92 if v<=0.04045 else ((v+.055)/1.055)**2.4 for v in rgb]
        return sum(v*w for v,w in zip(rgb,(.2126,.7152,.0722)))
    check_theme(check=True)
    contrasts=[]
    for mode in ('light','dark'):
        roles=THEME[mode]
        for surface in ('canvas','surface','wash','code'):
            for role in ('text','muted','accent','error'):
                l1,l2=sorted([luminance(roles[surface]),luminance(roles[role])])
                ratio=(l2+.05)/(l1+.05)
                assert ratio>=4.5,(mode,surface,role,ratio)
                contrasts.append(dict(theme=mode,surface=surface,role=role,background=roles[surface],text=roles[role],ratio=round(ratio,2)))
        for role,surface in [('button_text','button'),('control','surface'),('scrollbar','canvas')]:
            l1,l2=sorted([luminance(roles[surface]),luminance(roles[role])])
            ratio=(l2+.05)/(l1+.05)
            assert ratio >= (4.5 if role=='button_text' else 3),(mode,surface,role,ratio)
            contrasts.append(dict(theme=mode,surface=surface,role=role,background=roles[surface],text=roles[role],ratio=round(ratio,2)))
    result=dict(html_pages=len(pages),local_links_checked=count,selected_text_contrasts=contrasts,
                limitation='Static paths and selected token contrast only; not a complete WCAG audit')
    (ROOT/'docs/vive/results/site-integrity.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':main()
