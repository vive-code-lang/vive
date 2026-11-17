"""Compare fragmented H.261/H.263 parsing and decoded pictures with pinned FFmpeg."""
import argparse
import io
from pathlib import Path
import re
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))


def decode(build, data, codec):
    args = [build/'ffmpeg', '-nostdin','-hide_banner','-v','error','-threads','1','-f',codec,
            '-i','pipe:0','-map','0:v:0','-f','framemd5','pipe:1']
    result = subprocess.run(args, input=data, capture_output=True)
    # Decode, filter and encoder threads can report their shutdown in either
    # order on a rejected stream. Within each component the order is stable.
    channels = {}
    for line in re.sub(rb' @ 0x[\da-fA-F]+', b'', result.stderr).splitlines():
        context, _, _ = line.partition(b']')
        channels.setdefault(context, []).append(line)
    return result.returncode, result.stdout, channels


def encode(build, codec):
    raw = bytearray()
    for t in range(6):
        for plane in range(3):
            w, h = 176 >> bool(plane), 144 >> bool(plane)
            raw.extend((((x + 3*t)*7) ^ ((y + t)*11) ^ (plane*53)) & 255
                       for y in range(h) for x in range(w))
    args = [build/'ffmpeg', '-v','error','-f','rawvideo','-pixel_format','yuv420p','-video_size','176x144',
            '-framerate','25','-i','pipe:0','-c:v',codec,'-f',codec,'pipe:1']
    return subprocess.run(args, input=raw, capture_output=True, check=True).stdout


def split_stream(data):
    yield [data]
    yield [data[i:i+79] for i in range(0, len(data), 79)]
    at = i = 0
    chunks = []
    sizes = (1, 2, 3, 8, 63, 8192)
    while at < len(data):
        n = sizes[i % len(sizes)]
        chunks.append(data[at:at+n])
        at += n
        i += 1
    yield chunks
    cuts = {0, len(data)}
    for m in re.finditer(rb'\x00\x00[\x80-\x83]|\x00\x01', data):
        cuts.update(x for x in range(m.start()-1, m.end()+2) if 0 < x < len(data))
    points = sorted(cuts)
    yield [data[x:y] for x,y in zip(points,points[1:])]


def recovered(observation):
    source = io.BytesIO(observation)
    output = bytearray()
    calls = 0
    while line := source.readline():
        n = int(line.split()[2])
        buf = source.read(n)
        if len(buf) != n:
            raise ValueError('truncated parser observation')
        output.extend(buf)
        calls += 1
    return bytes(output), calls


def check(stock, checked, library, clips):
    scan = library.parent / 'check-legacy-parser-scan'
    subprocess.run(['make','-f','Makefile','-f',HERE.parent/'service_check.mk',f'CHECK_SOURCE={HERE/"scan.c"}',
                    f'CHECK_LIB={library}',f'CHECK_OUT={scan}',scan],cwd=stock,check=True)
    subprocess.run([scan],check=True)
    for build in (stock,checked):
        subprocess.run(['make','-f','Makefile','-f',HERE/'client.mk','short-parser-client'],cwd=build,check=True)
    streams = [(name, encode(stock,name)) for name in ('h261','h263')]
    streams.extend(('h263', path.read_bytes()) for path in clips)
    histories = calls = pictures = refusals = 0
    for codec, data in streams:
        baseline = decode(stock,data,codec)
        for chunks in split_stream(data):
            payload = b'\0'*4 + b''.join(struct.pack('>I',len(x)) + x for x in chunks) + b'\0'*8
            for mode in ('stream','complete'):
                expected, actual = [subprocess.run([build/'short-parser-client',codec,mode],input=payload,
                                                  capture_output=True,check=True).stdout for build in (stock,checked)]
                if actual != expected:
                    raise ValueError(f'{codec}, {mode}, {len(chunks)} fragments: parse results differ')
                media, count = recovered(actual)
                if media != data or decode(checked, media, codec) != baseline:
                    raise ValueError(f'{codec}, {mode}, {len(chunks)} chunks: recovered stream or decode changed')
                calls += count
                histories += 1
                refusals += baseline[0] != 0
                pictures += sum(bool(re.match(rb'\s*\d+,',line)) for line in baseline[1].splitlines())
    print(f'{histories} matching public parser histories; {calls} parser calls; {pictures} decoded pictures; {refusals} matching decoder refusals')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('stock',type=Path)
    p.add_argument('checked',type=Path)
    p.add_argument('library',type=Path)
    p.add_argument('h263',type=Path,nargs='*')
    a=p.parse_args()
    check(a.stock.resolve(),a.checked.resolve(),a.library.resolve(),a.h263)
