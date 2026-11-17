"""Compare registered AVC RTP payloads and shared aggregate/fragment assembly with stock."""
import argparse
from pathlib import Path
import random
import re
import struct
import subprocess

HERE = Path(__file__).resolve().parent


def annex_units(data):
    starts = list(re.finditer(rb'\x00\x00(?:\x00)?\x01', data))
    return [unit for i, mark in enumerate(starts)
            if (unit := data[mark.end():starts[i+1].start() if i+1 < len(starts) else len(data)])]


def packets(units):
    small = []
    for nal in units:
        if len(nal) < 1000:
            small.append(nal)
            if len(small) < 3:
                continue
        if small:
            yield b'\x78' + b''.join(struct.pack('>H',len(u)) + u for u in small)
            small = []
        if len(nal) >= 1000:
            for offset in range(1, len(nal), 496):
                end = min(offset + 496, len(nal))
                yield bytes([nal[0] & 0xe0 | 28, (nal[0] & 31) | (offset == 1) << 7 |
                             (end == len(nal)) << 6]) + nal[offset:end]
    yield from small


def cases():
    rng = random.Random(6306)
    for kind in range(32):
        for length in range(8):
            for mode in (0, 24, 128, 255):
                body = bytes((0xa0 | kind, mode))[:length] + rng.randbytes(max(0,length-2))
                yield 0, int(length%2 == 0), 31, 0, body
                yield 0, 0, 31, 1, body
    for skip in (0, 1, 2):
        for _ in range(200):
            n = rng.randrange(7)
            entries = []
            for i in range(n):
                unit = rng.randbytes(rng.randrange(13))
                entries.append(struct.pack('>H',len(unit))+unit)
            data = (b'\x42'*skip).join(entries)
            for src in (data, data[:-1], data+b'\x01\xff\x0a'):
                yield 1, skip, rng.choice((0,31,63,255)), rng.randrange(5)==0, src
    for length in (0,1,2,3,19,1024):
        data=rng.randbytes(length)
        for start in (0,1):
            for header in (0,1,2):
                for refuse in (0,1):
                    yield 2, header*2+start, 0, refuse, data


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('stock',type=Path); p.add_argument('checked',type=Path); p.add_argument('clips',type=Path,nargs='+')
    a=p.parse_args()
    records=list(cases())
    groups=[]
    for clip in a.clips:
        src=annex_units(clip.read_bytes())
        for name,wire in (('single', src),('STAP and FU', list(packets(src)))):
            start=len(records)
            records.extend((0, int(i == len(wire)-1), 31, 0, n) for i,n in enumerate(wire))
            groups.append((clip, name, start, len(records)))
    inputs=b''.join(struct.pack('>IBBBB',len(n),m,x,mask,e)+n for m,x,mask,e,n in records)
    runs=[]
    for build in (a.stock.resolve(),a.checked.resolve()):
        subprocess.run(['make','-f','Makefile','-f',HERE/'client.mk','avc-rtp-client'], cwd=build,check=True)
        result=subprocess.run([build/'avc-rtp-client'],input=inputs,capture_output=True,check=True)
        logs=re.sub(rb' @ 0x[\da-fA-F]+',b'',result.stderr).splitlines()
        runs.append((result.stdout, logs, build))
    if runs[0][1] != runs[1][1]:
        raise ValueError('registered handler diagnostics differ')
    cursor=[0,0]; payloads=[]
    for i,(mode,_,_,_,_) in enumerate(records):
        pair=[]
        for j,(blob,_,_) in enumerate(runs):
            offset=cursor[j]
            status,size,idx,ts=struct.unpack_from('>iiII',blob,offset)
            start=offset+16+1024*(mode==1); end=start+size
            pair.append((status,blob[offset:end],blob[start:end]))
            cursor[j]=end
        if pair[0] != pair[1]:
            raise ValueError(f'RTP callback {i}, mode {mode} differs (return, metadata, counters or bytes)')
        payloads.append(pair[0][2])
    if [len(x[0]) for x in runs] != cursor:
        raise ValueError('extra callback output')
    decoded=0
    for clip,name,start,end in groups:
        annex=b''.join(payloads[start:end])
        cmd=['-nostdin','-loglevel','error','-threads','1','-f','h264','-i','pipe:0','-f','framemd5','-']
        original=subprocess.run([runs[0][2]/'ffmpeg',*cmd],input=clip.read_bytes(),capture_output=True,check=True).stdout
        for _,_,build in runs:
            recovered=subprocess.run([build/'ffmpeg',*cmd],input=annex,capture_output=True,check=True).stdout
            if original != recovered: raise ValueError(f'{clip.name} failed {name} RTP recovery')
        decoded+=sum(bool(re.match(rb'\s*\d+,', line)) for line in original.splitlines())
    print(f'{len(records)} RTP packets and helper calls, {len(runs[0][1])} diagnostics and {decoded} reconstructed frame checksums matched')


if __name__=='__main__':
    main()
