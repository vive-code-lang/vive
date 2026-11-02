# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Count the original Vividas open/drain/close with the first packet held past close."""
import gzip
import json
from pathlib import Path
import sys
import urllib.request

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from sdk import ORIGINS, archives, counter_result, issuer, link, observation, provider, sdk

CASINO='https://samples.ffmpeg.org/archive/extension/viv/unknown+unknown+unknown+unknown+casinoroyale_210.viv'
ARMS=('fixed-native','installed','all-local')


def build(study,args):
    root,port=study.output(args.cache),study.source(args.sources,'port')
    core=issuer(study,args)
    pkg=port/'ports/ffmpeg/vividas'
    movie=root/'casino.viv'
    if not movie.exists():
        movie.write_bytes(args.inputs['casino'].read_bytes() if 'casino' in args.inputs else urllib.request.urlopen(CASINO).read())
    (root/'declared-mono.viv').write_bytes(gzip.decompress((HERE/'declared-mono.viv.gz').read_bytes()))
    for arm in ARMS[1:]:
        output=root/'providers'/arm
        if not (output/'libvive_vividas_inline.a').exists():
            provider(port,core,args.cc,output,'vividas',local_exports=arm=='all-local')
    receipts=[]
    for origin in ORIGINS:
        stock=sdk(args,origin)
        for arm in ARMS:
            dest=root/origin/arm
            dest.mkdir(parents=True,exist_ok=True)
            if not (dest/'contact').exists():
                patches=[pkg/n for n in ('native.patch','packet-clock.patch','xor-alignment.patch','index-tail.patch')]
                flags,providers=[],[]
                if arm!='fixed-native':
                    output=root/'providers'/arm
                    patches.append(pkg/'ffmpeg.patch')
                    flags=['-DCONFIG_LIBVIVE_VIVIDAS_INLINE=1','-I'+str(output/'include')]
                    providers=[output/'libvive_vividas_inline.a']
                libs=archives(stock,dest,patches,flags)
                link(stock,dest/'drain',libs,providers,HERE/'drain.c')
                link(stock,dest/'contact',libs,providers,HERE/'contact.c',wraps=('av_get_packet','ff_alloc_extradata'))
                link(stock,dest/'ffmpeg',libs,providers,program='ffmpeg')
            receipts.append(dict(origin=origin,arm=arm,sdk=str(stock),source=study.manifest['sources']['port']['revision']))
    (root/'build.json').write_text(json.dumps(receipts,indent=2)+'\n')


def jobs(study,products,work):
    from model import Job
    root=study.output(products.cache)
    jobs=[]
    for origin in ORIGINS:
        for film in ('casino','declared-mono'):
            counted,direct={},{}
            for arm in ARMS:
                dest=root/origin/arm;movie=root/(film+'.viv')
                counted[arm]=[sys.executable,HERE.parent/'count.py','start',dest/'drain',movie]
                direct[arm]=[sys.executable,HERE/'qualify.py',dest,movie]
            jobs.append(Job(f'{origin}-{film}',counted,observation,1,'complete retained-packet drain',
                            inner_timer=counter_result,qualification=direct))
    return jobs
