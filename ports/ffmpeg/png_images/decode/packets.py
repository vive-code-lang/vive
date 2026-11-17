"""Exercise the packet decoder with explicit flags, extradata and deterministic frame storage."""
import argparse
import json
from pathlib import Path
import random
import shlex
import struct
import subprocess
import sys
import zlib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from apng.check import frames, records
from png_file_check import assemble, bad_vectors, chunk, chunks, vectors

def observer(build, link, out):
    flags = dict(line.split('=',1) for line in (build/'ffbuild/config.mak').read_text().splitlines() if '=' in line)
    libs = ('avcodec', 'swresample', 'avutil')
    cmd = [flags['CC'], '-O2', '-I', build, '-I', build/'src', HERE/'observe.c', '-o',out,
           *shlex.split(flags['LDFLAGS']),'-L',link,*(build/f'lib{s}/lib{s}.a' for s in libs)]
    for lib in libs: cmd += shlex.split(flags['EXTRALIBS-'+lib])
    subprocess.run(cmd,check=True)
    return out

def write_packets(path, extra, packets):
    with path.open('wb') as out:
        out.write(struct.pack('<I',len(extra))+extra+struct.pack('<I',len(packets)))
        for flag,data in packets:
            out.write(struct.pack('<II',flag,len(data))+data)

def apng_parts(entries):
    extra=bytearray(); packets=[]
    for kind,data in entries:
        if kind==b'fcTL':
            packets.append(bytearray())
        (packets[-1] if packets else extra).extend(chunk(kind,data))
    return bytes(extra),[(int(i==0),s) for i,s in enumerate(packets)]

def cases():
    base=vectors()[6]
    for name,payload in bad_vectors()[0].items():
        if name=='image-limit':
            # This standalone-only refusal makes an 8193x8193 RGB frame.
            # Exercise its native dimensions through header-only discard.
            yield name, 'png', b'',[(1,payload)], (0,48,0,100,1)
            continue
        options=(0,0,0,100,1)
        yield name,'png',b'',[(1,payload)], options
        if name.startswith('crc'):
            for crc in (1,9):
                yield f'{name}-{crc}','png',b'',[(1,payload)],(crc,0,0,100,1)
    constants=list(chunks(base.data))
    for strict in (0,1):
        yield f'no-iend-{strict}','png',b'',[(1,assemble(constants[:-1]))],(0,0,strict,100,1)
    for fail_at, negative in [(1, 0), (2, 0), (0, 1)]:
        yield f'allocator-{fail_at}-{negative}', 'png', b'', [(1,base.data),(0,base.data)], (0,0,0,100,1,fail_at,negative)
    for threads in (1,4):
        yield f'delta-{threads}','png',b'',[(1,base.data),(0,base.data),(0,base.data)],(0,0,0,100,threads)
    raw=bytes.fromhex('49492a0008000000010012010300010000000600000000000000')
    profile=b'Exif\0\0'+raw
    exif=b'\nexif\n  '+str(len(profile)).encode()+b'\n'+profile.hex().encode()
    for name,attributes in [
        ('text',[(b'tEXt',b'High\xf0\0\x10t\xa4'),(b'zTXt',b'Zip\0\0'+zlib.compress(b'caf\xe9'))]),
        ('raw-exif',[(b'tEXt',b'Raw profile type exif\0'+exif)]),
        ('raw-exif-fallback',[(b'tEXt',b'Raw profile type exif\0\ncorrupt')]),
        ('exif',[(b'eXIf',raw)]),('icc',[(b'iCCP',b'Named\0\0'+zlib.compress(b'profile value'))]),
        ('icc-long',[(b'iCCP',b'n'*81+b'\0\0'+zlib.compress(b'profile'))]),
        ('color',[(b'gAMA',struct.pack('>I',45455)),(b'cICP',bytes((1,13,0,1))),(b'sBIT',b'\x05'*3),
                  (b'cLLI',struct.pack('>II',4000000,520000)),(b'mDCV',struct.pack('>8H2I',*range(100,108),5000000,7))]),
        ('short-color',[(b'cHRM',b'\1\2\3\4\5'),(b'sTER',b''),(b'pHYs',b'\0\0\0\3')]),
    ]:
        yield name,'png',b'',[(1,assemble([constants[0],*attributes,*constants[1:]]))],(0,0,0,100,1)
    # Native pngdec also accepts an MNG signature, the LOCO transform, and
    # several packed RGB combinations. Generate the pass bytes independently.
    for color, depth, transform in [(2,2,0),(2,4,0),(6,2,0),(6,4,0),(2,8,64),(6,8,64),(2,16,64),(6,16,64)]:
        width, height = 17, 13
        bits = depth * (3 if color == 2 else 4)
        for adam in (0,1):
            passes = [(0,0,1,1)] if not adam else [(0,0,8,8),(4,0,8,8),(0,4,4,8),(2,0,4,4),(0,2,2,4),(1,0,2,2),(0,1,1,2)]
            raw = bytearray()
            rand = random.Random(73)
            for x, y, dx, dy in passes:
                n = (len(range(x,width,dx))*bits + 7)//8
                for row in range(y,height,dy):
                    raw.extend(bytes([row%5])+rand.randbytes(n))
            header = struct.pack('>IIBBBBB',width,height,depth,color,0,transform,adam)
            image = assemble([(b'IHDR',header),(b'IDAT',zlib.compress(raw)),(b'IEND',b'')])
            if transform: image = bytes.fromhex('8a4d4e470d0a1a0a') + image[8:]
            yield f'native-{color}-{depth}-{transform}-{adam}','png',b'',[(1,image)],(0,0,0,100,1)
    f=frames()
    example = records(13, 9, f)
    for fail_at, negative in [(1, 0), (2, 0), (4, 0), (0, 1)]:
        yield f'apng-allocator-{fail_at}-{negative}', 'apng', *apng_parts(example), (0,0,0,100,1,fail_at,negative)
    for color,depth in ((0,1),(0,2),(0,4),(0,8),(2,16),(3,1),(3,2),(3,4),(3,8),(4,8),(4,16),(6,8),(6,16)):
        attrs=[(b'PLTE',bytes(range(24))), (b'tRNS',bytes(range(8)))] if color==3 else []
        data=records(13,9,f,color=color,depth=depth,metadata=attrs)
        for threads in (1,4):
            yield f'apng-{color}-{depth}-{threads}','apng',*apng_parts(data),(0,0,0,100,threads)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('stock-build','checked-build','link','out'):
        p.add_argument('--'+name,type=Path,required=True)
    a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True)
    probes=[observer(build,a.link,a.out/('observe-'+mode)) for mode,build in [('stock',a.stock_build),('checked',a.checked_build)]]
    count=0
    for name,codec,extra,packets,options in cases():
        if len(options) == 5:
            options += (0,0)
        path=a.out/(name+'.packets')
        write_packets(path,extra,packets)
        results=[subprocess.run([exe,codec,*map(str,options),path],capture_output=True,check=True).stdout for exe in probes]
        if results[0]!=results[1]:
            raise AssertionError(f'{name}: {len(results[0])} reference bytes, {len(results[1])} checked bytes')
        count+=1
    (a.out/'result.json').write_text(json.dumps({'packet_cases':count})+'\n')
    print(f'{count} matched packet cases')

if __name__=='__main__':
    main()
