"""Compare both generations of an indexed frame against unmodified libswscale."""
import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from swscale.frame_checks import matching_frames
from swscale.registered.check import probe


def cases():
    shapes = ((1,1),(3,2),(7,5),(16,4),(31,7),(65,3))
    # Two modern frame variants and seven raw full/sliced/overlapping layouts.
    layouts = ((0,0),(1,0),(2,1),(3,2),(0,3),(3,3),(4,0),(5,1),(4,2))
    for src, dst, (w,h), (layout,method) in product(range(6),range(8),shapes,layouts):
        yield src,dst,w,h,layout,method
    for src,dst,(w,h) in product(range(6),(6,7),shapes):
        yield src,dst,w,h,6,0  # overlapping output planes, independent indices
    for dst,(w,h) in product(range(8),shapes):
        yield 0,dst,w,h,7,1    # the next raw slice sees the overwritten input palette


def cli(stock, vive):
    width,height = 13,8
    inputs = ('pal8','rgb8','bgr8','rgb4_byte','bgr4_byte','gray')
    outputs = ('rgb24','bgr24','rgba','bgra','argb','abgr','gbrp','gbrap')
    total = 0
    for source,target in product(inputs,outputs):
        data = bytearray()
        for frame in range(2):
            data.extend((i*83 + frame*19) & 255 for i in range(width*height))
            if source == 'pal8':
                data.extend((i*47 ^ (i>>3) ^ (frame*179)) & 255 for i in range(1024))
        arguments = ['-nostdin','-loglevel','error','-f','rawvideo','-pixel_format',source,'-video_size',
                     f'{width}x{height}','-i','pipe:0','-vf','format='+target,'-f','rawvideo','pipe:1']
        a,b = (subprocess.check_output([program,*arguments],input=data) for program in (stock,vive))
        channels = 3 if target in ('rgb24','bgr24','gbrp') else 4
        assert a == b and len(b) == 2*width*height*channels, (source,target)
        total += len(b)
    return {'conversions':len(inputs)*len(outputs),'output_bytes':total}


def dispatch(build, link, cc, runtime, tmp):
    names = ('packed','planar','shared')
    objects = []
    for i, name in enumerate(names):
        root = 'sws_pal_' + name
        source = (link / (root+'.c')).read_text()
        start = source.index('{',source.index('bool vive_'+root+'(')) + 1
        observed = tmp / (root+'.c')
        observed.write_text('extern _Atomic unsigned long palette_calls[3];\n' +
                            source[:start] + f'\n  ++palette_calls[{i}];\n' + source[start:])
        obj = observed.with_suffix('.o')
        subprocess.run([cc,'-std=c11','-O2','-I',runtime,'-c',observed,'-o',obj],check=True)
        objects.append(obj)
    exe = tmp/'observed'
    probe(build,exe,cc,link,HERE/'probe.c',cflags=('-DOBSERVE_PALETTE',),objects=objects)
    totals = {}
    for cpu, method in product(('0','1'),range(4)):
        requested = ''.join(' '.join(map(str,case))+'\n' for case in cases() if case[-1]==method)
        outcome = subprocess.run([exe,cpu],input=requested,text=True,stdout=subprocess.DEVNULL,
                                 stderr=subprocess.PIPE,check=True)
        row = re.search(r'^palette calls (\d+) (\d+) (\d+)$',outcome.stderr,re.M)
        hits = dict(zip(names,map(int,row.groups())))
        assert hits['packed'] and hits['planar']
        totals[cpu+'-'+('full','slices','bottom','frame')[method]] = hits
    assert any(row['shared'] for row in totals.values())
    return totals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('stock','vive','link'):
        parser.add_argument('--'+name, type=Path, required=True)
    parser.add_argument('--cc', default='clang')
    parser.add_argument('--runtime', type=Path, default=HERE.parents[3]/'core/runtime')
    parser.add_argument('--programs',nargs=2,type=Path,metavar=('STOCK_FFMPEG','CHECKED_FFMPEG'))
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        ref, cand = Path(tmp)/'stock', Path(tmp)/'vive'
        probe(args.stock.resolve(),ref,args.cc,None,HERE/'probe.c')
        probe(args.vive.resolve(),cand,args.cc,args.link.resolve(),HERE/'probe.c')
        counts = Counter()
        for cpu, case, result in matching_frames(ref,cand,cases):
            counts['frame' if case[-1] == 3 else 'raw'] += 2
            if case[-2] >= 4: counts['aliased'] += 2
            counts['bytes'] += len(result)
        for sf,df,w in product(range(6),range(8),(1,31)):
            inputs = ['guard',str(sf),str(df),str(w)]
            assert subprocess.check_output([ref,*inputs]) == subprocess.check_output([cand,*inputs])
            counts['guarded'] += 1
        hits = dispatch(args.vive.resolve(),args.link.resolve(),args.cc,args.runtime.resolve(),Path(tmp))
    result={'frames':dict(counts),'dispatch':hits}
    if args.programs:
        result['cli']=cli(*args.programs)
    print(json.dumps(result,sort_keys=True))

if __name__ == '__main__':
    main()
