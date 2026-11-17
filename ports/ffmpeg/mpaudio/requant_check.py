"""Verify fixed Layer III tables and requantization against the pinned scalar decoder."""
import argparse
import json
from pathlib import Path
import subprocess as sp
import sys

HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE))
from fixed_tablegen import generator


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--native',type=Path,required=True);p.add_argument('--out',type=Path,required=True)
    p.add_argument('--ffmpeg-source',type=Path,required=True);p.add_argument('--ffmpeg-build',type=Path,required=True)
    p.add_argument('--cc',default='cc');p.add_argument('--sanitize',action='store_true');a=p.parse_args()
    out=a.out.resolve();out.mkdir(parents=True,exist_ok=True);source=a.ffmpeg_source.resolve();build=a.ffmpeg_build.resolve()
    upstream=(source/'libavcodec/mpegaudiodec_template.c').read_text();start=upstream.index('static inline int l3_unscale(')
    (out/'pinned_unscale.h').write_text(upstream[start:upstream.index('\n}',start)+2]+'\n')
    c=out/'requant.c'
    with c.open('wb') as f:sp.run([a.native.resolve(),'export',HERE/'requant.vive','mp3_requant_fixed','vive_mp3_requant_fixed'],stdout=f,check=True)
    exe=out/'requant-probe';flags=['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer'] if a.sanitize else ['-O2']
    sp.run([a.cc,*flags,'-I',out,'-I',ROOT/'core/runtime','-I',build,'-I',source,
            HERE/'requant_probe.c',c,build/'libavcodec/libavcodec.a',build/'libavutil/libavutil.a','-lm','-pthread','-o',exe],check=True)
    tablegen = generator(a.native.resolve(), out / 'tablegen')
    files=[]
    for order in ('little','big'):
        t=out/(order+'.bin')
        with t.open('wb') as data:
            sp.run([tablegen, order], stdout=data, check=True)
        files.append(t)
    record=json.loads(sp.check_output([exe,*files]));record['sanitized']=a.sanitize
    (out/'requant-results.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record))

if __name__=='__main__':main()
