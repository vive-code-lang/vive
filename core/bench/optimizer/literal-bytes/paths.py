"""Exercise private returns, windowed calls and real parsers against the Core machine."""
import argparse
import binascii
from itertools import chain
from pathlib import Path
import struct
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[2]
MAX=(1<<64)-1

def octets(b):
    return ','.join(map(str,b)) or '-'

def cases():
    rows={}
    def add(name,data,words,after=None,start=0,count=0):
        rows.setdefault(name,[]).append(f'{name} {octets(data)} {start} {count} {octets(words)} {octets(data if after is None else after)}')
    for tag in (b'\x11\x22',b'\x22\x11'):
        for field in (0x563412,0xffffff):
            header=tag+b'abc'+field.to_bytes(3,'little')+b'X'+b'\x23\x45\x67\x89'+b'pad'
            for n in range(len(header)+1):
                data=header[:n]
                add('observe_word',data,[int.from_bytes(data[:2],'big') if n>=2 else 41])
                add('recover_length',data,([int.from_bytes(data[9:13] if n>=13 else data[:2],'little')] if n>=2 else []))
                changed=bytearray(data)
                if n>=2: changed[:2]=b'\x88\x99'
                add('write_first',data,[int.from_bytes(data[9:13],'little')] if n>=13 else [],changed)
                add('never_fits',data,[])
                for start in (0,1,3):
                    wrapped=bytes([91])*start+data
                    for count in (*range(n+2),MAX):
                        valid=13<=count<=n and tag==b'\x11\x22' and field<0xffffff
                        add('projected_header',wrapped,[field^0x23456789 if valid else 77],start=start,count=count)
                    add('projected_header',wrapped,[77],start=MAX,count=n)
    for size in (0,11,12,47,0xfffffff0,0xffffffff):
        h=b'RIFF'+struct.pack('<I',size)+b'WAVE'
        for bad in (-1,0,8):
            data=bytearray(h+b'tail')
            if bad>=0:data[bad]^=64
            for n in range(len(data)+1):
                ok=n>=12 and bad<0 and size>=12
                add('wav_stream_start',data[:n],[MAX if size==0xffffffff else size-4] if ok else [])
    headers=[(1,1,2,0),(31,57,6,1),(0,1,2,0),(0x4000001,1,2,0)]
    headers.extend((2,2,color,0) for color in range(7))
    headers.append((2,2,6,2))
    for w,h,color,inter in headers:
        ihdr=b'IHDR'+struct.pack('>IIBBBBB',w,h,8,color,0,0,inter)
        png=b'\x89PNG\r\n\x1a\n'+struct.pack('>I',13)+ihdr+struct.pack('>I',binascii.crc32(ihdr))
        for bad in (-1,0,11,13,31):
            data=bytearray(png+b'abcd')
            if bad>=0:data[bad]^=32
            for n in range(len(data)+1):
                ok=n>=33 and bad<0 and 0<w and 0<h and w*h<=0x4000000 and color in (0,2,3,4,6) and inter<=1
                add('png_file_header',data[:n],[w,h] if ok else [])
    state=bytes.fromhex('0123456789abcdeffedcba9876543210')+bytes(72)
    for n in range(99):
        data=bytes((i*29+77)%256 for i in range(n))
        add('md5_init',data,[88] if n>=88 else [],state+data[88:] if n>=88 else data)
    return rows

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--core',type=Path,default=CORE)
    p.add_argument('--cc',default='cc')
    p.add_argument('--sanitize',action='store_true')
    p.add_argument('--native-only',action='store_true')
    args=p.parse_args(); core=args.core.resolve(); ports=core.parent/'ports/ffmpeg'
    sources=dict.fromkeys(('projected_header','observe_word','write_first','recover_length','never_fits'),HERE/'paths.vive')
    sources.update(wav_stream_start=ports/'wav_stream.vive',png_file_header=ports/'png_file.vive',md5_init=core/'std/md5.vive')
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp); units=[]; rows=cases()
        for name,source in sources.items():
            unit=work/(name+'.c'); units.append(unit)
            with unit.open('w') as f:
                subprocess.run([core/'.lake/build/bin/nativeC','export',source,name,'vive_'+name],stdout=f,check=True)
        inputs={source:work/(source.stem+'.cases') for source in sources.values()}
        for source,cases_file in inputs.items():
            entries=[row for k,s in sources.items() if s==source for row in rows[k]]
            cases_file.write_text('\n'.join(entries)+'\n')
        if not args.native_only:
            subprocess.run(['lake','env','lean','--run',HERE/'reference.lean',*chain.from_iterable(inputs.items())],
                           cwd=core,check=True)
        exe=work/'native'
        flags=['-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-pie','-no-pie'] if args.sanitize else []
        subprocess.run([args.cc,'-std=c11','-O3',*flags,'-I',core/'runtime',HERE/'paths.c',*units,'-o',exe],check=True)
        subprocess.run([exe,*inputs.values()],check=True)

if __name__=='__main__': main()
