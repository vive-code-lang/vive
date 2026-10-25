#!/usr/bin/env python3
"""Check generated local paths, anchor references, and selected palette contrast."""
from html.parser import HTMLParser
import json
from pathlib import Path
from urllib.parse import unquote, urlsplit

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
    contrasts=[]
    for background,colors in [('#FFF5DD',['#193733','#47665B','#216452']),('#142B26',['#FFF5DD','#B4CFBE','#F4BE59'])]:
        for color in colors:
            l1,l2=sorted([luminance(background),luminance(color)])
            ratio=(l2+.05)/(l1+.05);assert ratio>=4.5
            contrasts.append(dict(background=background,text=color,ratio=round(ratio,2)))
    result=dict(html_pages=len(pages),local_links_checked=count,selected_text_contrasts=contrasts,
                limitation='Static paths and selected token contrast only; not a complete WCAG audit')
    (ROOT/'docs/vive/results/site-integrity.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':main()
