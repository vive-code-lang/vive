#!/usr/bin/env python3
"""Compare complete packets, images, public errors and diagnostics for three packed raster codecs."""
import argparse
from collections import Counter
from dataclasses import replace
from pathlib import Path
import random
import struct
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'testing'))
from image_probe import Case, build_probe, results


def multibyte(n):
    result = [n & 127]
    n >>= 7
    while n:
        result.append(128 | n & 127)
        n >>= 7
    return bytes(reversed(result))


def cases(samples=None):
    rng = random.Random(437)
    def ptx_header(w,h,offset,bits):
        return struct.pack('<HHIHHH',offset,0,0,w,h,bits)+bytes(max(0,offset-14))
    for w,h in ((1,1),(5,4),(129,3)):
        row = w*2
        full = rng.randbytes(row*h)
        for bits in (16,17,23):
            for offset in (14,44,47):
                for size in sorted({row,row+1,max(row,row*h-1),row*h}):
                    payload = full[:size]
                    kept = (len(payload)//row)*row
                    image = full[:kept]+bytes([165])*(row*h-kept)
                    for flip in range(2):
                        yield Case('ptx/read',0,0,0,ptx_header(w,h,offset,bits)+payload,flags=flip),image
    for data in (bytes(13),ptx_header(3,2,44,24)+bytes(12),ptx_header(0,3,44,16),
                 ptx_header(3,1,44,16)[:20],ptx_header(3,1,14,16)+bytes(5)):
        yield Case('ptx/refusal',0,0,0,data,success=False),None

    def alias_header(w,h,bits):
        return struct.pack('>5H',w,h,0,0,bits)
    def alias_wire(rows,w,h,depth):
        out = bytearray(alias_header(w,h,depth*8))
        for row in rows:
            x=0
            while x<w:
                value=row[x*depth:(x+1)*depth]
                count=1
                while count<255 and x+count<w and row[(x+count)*depth:(x+count+1)*depth] == value:
                    count+=1
                out.append(count)
                out+=value
                x+=count
        return bytes(out)
    for depth in (1,3):
        for w in (1,3,33,254,255,256,511,600):
            h=3
            image=[rng.randbytes(depth)*w,rng.randbytes(depth*w),
                   b''.join(bytes([((x//5)*7)&255])*depth for x in range(w))]
            for flip in (0,1):
                packet=alias_wire(image,w,h,depth)
                yield Case('alias/read',1,0,0,packet,flags=flip),b''.join(image)
                expected=alias_wire(image[::-1] if flip else image,w,h,depth)
                yield Case('alias/write',3,w,h,b''.join(image),depth*8,flip),expected
        for missing in range(depth):
            data=alias_header(4,1,depth*8)+b'\x04'+b'\xab'*missing
            yield Case('alias/short-sample',1,0,0,data),bytes(4*depth)
    alias_bad=[bytes(9),alias_header(1,1,16),alias_header(0,1,8),
               alias_header(1,1,8)+bytes([0,14]),alias_header(1,1,8)+bytes([2,14]),
               alias_header(2,2,24)+bytes([1,1,1,1]),alias_header(1,1,8)+bytes([1,1,1,2]),
               alias_header(257,2,8)]
    for data in alias_bad:
        yield Case('alias/refusal',1,0,0,data,success=False),None
    for w in (1,7,8,9,127,128,129,1023,16383,16384):
        h=3
        pitch=(w+7)//8
        image=[rng.randbytes(pitch) for _ in range(h)]
        pixels=b''.join(image)
        hdr=b'\0\0'+multibyte(w)+multibyte(h)
        for flags in (0,1,4):
            expected=hdr+b''.join(image[::-1] if flags&1 else image)
            yield Case('wbmp/write',4,w,h,pixels,1,flags),expected
            for n in sorted({0,1,pitch,pitch*h-1,pitch*h,pitch*h+6}):
                tail=pixels+b'abcdef'
                expected=tail[:min(n,len(pixels))]+bytes([165])*max(0,len(pixels)-n)
                yield Case('wbmp/read',2,0,0,hdr+tail[:n],flags=flags),expected
    for width in (b'\x80\x04',b'\x90\x80\x80\x80\x04'):
        yield Case('wbmp/overlong',2,0,0,b'\x80\x00\x9f'+width+b'\x01\x5a'),b'\x5a'
    for data in (b'\x01\x00\x08\x08',b'\x00',b'\x00\x00\x81',b'\x00\x00\x00\x01'):
        yield Case('wbmp/refusal',2,0,0,data,success=False),None
    if samples:
        for name,mode in [('ptx/_113kw_pic.ptx',0),('aliaspix/first.pix',1),('aliaspix/firstgray.pix',1)]:
            yield Case('fate/'+name,mode,0,0,(samples/name).read_bytes()),None


def check(stock,vive,samples=None):
    xs=list(cases(samples))
    stream=b''.join(case.wire() for case,_ in xs)
    # PTX widens a negative AVFrame linesize to unsigned in upstream C. Its
    # positive-stride read supplies the same logical pixels without that overrun.
    reference=b''.join((replace(case,flags=0) if case.mode==0 and case.flags&1 else case).wire() for case,_ in xs)
    count=Counter()
    for (case,expected),(before,old),(after,new) in zip(xs,results(stock,reference),results(vive,stream),strict=True):
        assert (before[0]==0)==case.success,(case.name,before)
        assert before==after,(case.name,before,after)
        assert old==new,(case.name,'stock payload',len(old),len(new))
        if expected is not None:
            assert new==expected,(case.name,'independent payload',len(new),len(expected))
        count[case.name.partition('/')[0]]+=1
    return count


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stock-build',type=Path,required=True)
    p.add_argument('--vive-build',type=Path,required=True)
    p.add_argument('--samples',type=Path)
    a=p.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        work=Path(temp)
        stock,vive=work/'stock',work/'vive'
        build_probe(a.stock_build.resolve(),stock,HERE/'probe.c')
        build_probe(a.vive_build.resolve(),vive,HERE/'probe.c')
        counts=check(stock,vive,a.samples)
        print(f'{sum(counts.values())} registered raster cases',dict(counts))
