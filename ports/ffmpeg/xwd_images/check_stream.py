#!/usr/bin/env python3
"""Compare fragmentation, flush and parser metadata through av_parser_parse2."""
import argparse
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'upstream'))
from avclient import client_link

TRACE = struct.Struct('=5i')


def cases():
    rng = random.Random(830)
    def frame(w,h,pitch,colors,name):
        head = struct.pack('>25I',100+len(name),7,2,8,w,h,0,0,8,1,8,8,pitch,3,0,0,0,8,256,colors,w,h,0,0,0)
        return head+name+rng.randbytes(colors*12+pitch*h)
    a, b = frame(3,5,3,2,b'XY'), frame(6,7,8,4,b'Xwd\0')
    data = [b'', a, a+b+a, a+b[:85], b[:137], rng.randbytes(133)+a+b, rng.randbytes(537)+a,
            rng.randbytes(104)+b[:9]]
    for header,colors,height,pitch in [(0,0,0,0),(100,0,0,0),(70,0,0,0),(0xfffffffe,0,1,105),
                                       (112,0x80000000,3,1),(0,3,0xffffffff,0xffffffff)]:
        fields = [0]*25
        fields[0],fields[1],fields[5],fields[12],fields[19] = header,7,height,pitch,colors
        data.append(struct.pack('>25I',*fields)+rng.randbytes(184)+a)
    for i,stream in enumerate(data):
        for chunk in (1,2,7,31,99,100,101,177,600):
            for complete in (0,1):
                yield struct.pack('=3I',len(stream),chunk,complete)+stream, [a,b,a] if i == 2 and not complete else None


def compile_probe(build, out, extra=()):
    cmd = client_link(build)
    cmd[cmd.index('-o')+1] = out
    cmd[1:1] = ['-O2','-I',str(build),'-I',str(build/'src'),HERE/'stream_probe.c',*extra]
    subprocess.run(cmd,cwd=build,check=True)


def check(stock,vive):
    jobs = list(cases())
    source = b''.join(data for data,_ in jobs)
    def trace(exe):
        return subprocess.run([exe],input=source,stdout=subprocess.PIPE,check=True).stdout
    reference = trace(stock)
    assert trace(vive) == reference, 'parser consumption, metadata or packets differed'
    at = 0
    for _,expected in jobs:
        packets = []
        while True:
            _,n,*_ = TRACE.unpack_from(reference,at)
            at += TRACE.size
            if n == -1: break
            if n: packets.append(reference[at:at+n])
            at += n
        if expected is not None: assert packets == expected
    assert at == len(reference)
    return len(jobs)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stock-build',type=Path,required=True)
    p.add_argument('--vive-build',type=Path,required=True)
    a = p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        stock,vive = root/'stock',root/'vive'
        compile_probe(a.stock_build.resolve(),stock)
        compile_probe(a.vive_build.resolve(),vive)
        print(f'{check(stock, vive)} matching XWD parser traces')
