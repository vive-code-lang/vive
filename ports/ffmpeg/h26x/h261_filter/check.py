"""Compare H.261 filtered macroblocks and encoded/decoded pictures with FFmpeg."""
import argparse
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent


def planes(w, h):
    data = bytearray()
    for t in range(8):
        for p in range(3):
            n, m = w >> bool(p), h >> bool(p)
            data.extend((((x+t*3)*7) ^ ((y+t)*13) ^ (p*53)) & 255 for y in range(m) for x in range(n))
    return data


def encode(build, size, quant, enabled, raw):
    args = [build/'ffmpeg','-v','error','-f','rawvideo','-pixel_format','yuv420p','-video_size',size,
            '-framerate','25','-i','pipe:0','-c:v','h261','-q:v',str(quant),
            '-flags','+loop' if enabled else '-loop','-f','h261','pipe:1']
    return subprocess.run(args, input=raw, capture_output=True, check=True).stdout


def decode(build, stream):
    args = [build/'ffmpeg','-v','error','-threads','1','-f','h261','-i','pipe:0',
            '-f','framemd5','pipe:1']
    return subprocess.run(args, input=stream, capture_output=True, check=True).stdout


def check(stock, checked, lib):
    exe = lib.parent / 'test-h261-loop-filter'
    subprocess.run(['make','-f','Makefile','-f',HERE.parent/'service_check.mk',f'CHECK_SOURCE={HERE/"pixels.c"}',
                    f'CHECK_LIB={lib}',f'CHECK_OUT={exe}',exe],cwd=stock,check=True)
    subprocess.run([exe],check=True)
    streams = pictures = 0
    for w,h in ((176,144),(352,288)):
        raw = planes(w,h)
        for q in (4,13):
            for enabled in (0,1):
                original, candidate = [encode(build, f'{w}x{h}', q, enabled, raw) for build in (stock,checked)]
                if candidate != original:
                    raise ValueError(f'H.261 encoded stream changed: {w}x{h}, q={q}, loop={enabled}')
                baseline = decode(stock, original)
                if decode(checked, candidate) != baseline:
                    raise ValueError(f'H.261 decoded pixels changed: {w}x{h}, q={q}, loop={enabled}')
                streams += 1
                pictures += sum(bool(re.match(rb'\s*\d+,',row)) for row in baseline.splitlines())
    print(f'{streams} byte-identical encoded streams and {pictures} matching decoded pictures')


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('stock',type=Path)
    p.add_argument('candidate',type=Path)
    p.add_argument('library',type=Path)
    a=p.parse_args()
    check(a.stock.resolve(),a.candidate.resolve(),a.library.resolve())
