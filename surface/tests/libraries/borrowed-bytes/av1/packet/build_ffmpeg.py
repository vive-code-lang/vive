#!/usr/bin/env python3
"""Reproduce the receiver's minimal FFmpeg build from an isolated prepared source."""
import argparse
import json
from pathlib import Path
import subprocess
import time


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('source',type=Path)
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--distribution',choices=('official','git'),required=True)
    p.add_argument('--profile',choices=('stock','core','surface'),required=True)
    p.add_argument('--library',type=Path)
    p.add_argument('--jobs',type=int,default=8)
    args=p.parse_args()
    source=args.source.resolve();out=args.output.resolve()
    if not 1<=args.jobs<=32:raise ValueError('jobs must be within1..32')
    if (source/'RELEASE').read_text().strip()!='8.1.1':raise ValueError('receiver pins FFmpeg8.1.1')
    if out==source:raise ValueError('use an isolated out-of-tree build directory')
    if args.profile!='stock' and args.library is None:raise ValueError('checked profiles require their archive directory')
    out.mkdir(parents=True,exist_ok=True)
    data=dict(distribution=args.distribution,profile=args.profile,source=str(source),commands=[])
    configure=[source/'configure','--disable-everything','--disable-autodetect','--disable-doc','--disable-programs',
        '--disable-network','--disable-debug','--disable-x86asm','--enable-demuxer=obu','--enable-parser=av1',
        '--cc=clang-18','--host-cc=clang-18','--enable-version3','--optflags=-O2']
    if args.profile!='stock':
        library=args.library.resolve()
        configure+=['--enable-libvive-av1-obu','--extra-cflags=-I'+str(library),'--extra-ldflags=-L'+str(library)]
    for label,argv in [('configure',configure),('make',['make','-j'+str(args.jobs),
            'libavformat/libavformat.a','libavcodec/libavcodec.a','libavutil/libavutil.a'])]:
        start=time.monotonic()
        with (out/(label+'.log')).open('w') as log:
            actual=subprocess.run(list(map(str,argv)),cwd=out,stdout=log,stderr=subprocess.STDOUT)
        data['commands'].append(dict(label=label,argv=list(map(str,argv)),exit_code=actual.returncode,
            elapsed_seconds=time.monotonic()-start))
        (out/'build-receipt.json').write_text(json.dumps(data,indent=2)+'\n')
        print(args.distribution,args.profile,label,actual.returncode,flush=True)
        if actual.returncode:raise RuntimeError('FFmpeg '+label+' failed; inspect its build log')


if __name__=='__main__':main()
