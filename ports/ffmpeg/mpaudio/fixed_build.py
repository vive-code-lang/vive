"""Build the standalone MPEG Layer III fixed decoder without FFmpeg libraries."""
import argparse
import os
from pathlib import Path
import subprocess as sp
import sys

HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2];sys.path.insert(0,str(HERE))
from fixed_tablegen import emit_c, generator

EXPORTS={'packet':('mpa_prefix','mpa_footer'),'metadata':('mp3_stream_tag','mp3_present','mp3_clock','mp3_parser_clock'),
         'granule':('mp3_prepare','mp3_entropy_rows'),'fixed_frame':('mp3_hybrid_frame','mp3_pcm_frame'),'raw_output':('mp3_pcm_channels',)}


def build(native,out,cc='cc',sanitize=False):
    out=out.resolve();out.mkdir(parents=True,exist_ok=True);cs=[]
    for mod,names in EXPORTS.items():
        for name in names:
            c=out/(name+'.c');cs.append(c)
            with c.open('wb') as f:sp.run([native,'export',HERE/(mod+'.vive'),name,'vive_'+name],stdout=f,check=True)
    tables=out/'fixed_tables.c';emit_c(tables, generator(native, out/'tablegen'))
    exe=out/'vive-mp3-fixed';flags=['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer'] if sanitize else ['-O2']
    sp.run([cc,*flags,'-I',ROOT/'core/runtime',HERE/'fixed_probe.c',HERE/'fixed.c',HERE/'spectrum.c',HERE/'stream.c',tables,*cs,'-o',exe],check=True)
    return exe

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--native',type=Path,required=True);p.add_argument('--out',type=Path,required=True)
    p.add_argument('--cc',default=os.environ.get('CC','cc'));p.add_argument('--sanitize',action='store_true');a=p.parse_args()
    print(build(a.native.resolve(),a.out,a.cc,a.sanitize))
