"""Compare H.264 RTP session fields, extradata, diagnostics and allocator failure."""
import argparse
import base64
from pathlib import Path
import random
import re
import struct
import subprocess

HERE = Path(__file__).resolve().parent


def controls(clips):
    rng = random.Random(6184)
    for token in (b'0', b'1', b'2', b'-1', b'2tail', b' +3', b'2147483648', b'4294967295', b'9' * 120, b''):
        yield 'A', 0, b'packetization-mode\0' + token
        yield 'L', 0, b'fmtp: 96 packetization-mode=' + token + b';ignored=4'
    for i in range(256):
        pair = bytes(c for c in (i, (3*i+11)%256) if c)
        yield 'A', 0, b'profile-level-id\0' + pair + b'4d5a'
    for pair in (b'00', b'ff', b'FF', b' +', b'0x', b' 3', b'-9', b'8!', b'=d', b'\nA', b'f?', b'+f'):
        for pos in range(3):
            fields = [b'B4', b'E0', b'1f']
            fields[pos] = pair
            yield 'A', 0, b'profile-level-id\0' + b''.join(fields)
    for line in (b'fmtp:97 profile-level-id=42a01e;packetization-mode=2', b'fmtp:', b'framesize:128 3840-2160',
                 b'framesize:  96   -123', b'framesize:1 123\0-43', b'cliprect:0,0,720,576', b'', b'fmtp:01 sprop-parameter-sets='):
        yield 'L', 0, line
    yield 'N', 0, b''
    for field in (b'44-55', b'-55', b'11--17', b'  77- +12x', b'nothing', b'000901-100', b'1'*48+b'-79',
                  b'1'*49+b'-79', b'1'*50+b'-79', b' '*50+b'7-8', b'3'+b' '*48+b'X90', b'\0+58tail', b'19\0+31tail'):
        yield 'D', 0, b'  96  ' + field
    for n in range(5):
        yield 'C', 0, bytes(rng.randrange(256) if i%(1+n)==0 else 0 for i in range(32))
    sets = [b'Z0IAH5WoFAFuQA==,aM4G4g==', b'', b',', b',QUJD,', b'YQ,bA,,Yw', b'QQ==xxx,,,w',
            b'Y,%%,YQ==', b'A'*1022+b',QQ==', b'A'*1023+b',QQ==', b'A'*1024+b',QQ==', b'X'*3050+b',Yw==']
    for path in clips:
        src = path.read_bytes()
        marks = list(re.finditer(rb'\x00\x00(?:\x00)?\x01',src))
        params = []
        for at,nxt in zip(marks,marks[1:]):
            nal = src[at.end():nxt.start()]
            if nal and (nal[0]&31) in (7,8) and nal not in params:
                params.append(nal)
        if params:
            sets.append(b','.join(base64.b64encode(nal) for nal in params))
    for value in sets:
        for fail in range(5):
            yield 'A', fail, b'sprop-parameter-sets\0'+value
            yield 'S', fail, value
            yield 'L', fail, b'fmtp:96 ignored=x;sprop-parameter-sets='+value+b';packetization-mode=1'
    for _ in range(150):
        parts = [rng.choice((b'', b'=', b'?', base64.b64encode(rng.randbytes(rng.randrange(30)))))
                 for _ in range(rng.randrange(1,12))]
        yield 'A', rng.randrange(5), b'sprop-parameter-sets\0'+b','.join(parts)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('stock_build', type=Path)
    p.add_argument('library', type=Path)
    p.add_argument('clips', type=Path, nargs='*')
    args = p.parse_args()
    lib = args.library.resolve()
    exe = lib.parent/'check-rtp-avc-sdp'
    subprocess.run(['make', '-f', 'Makefile', '-f', HERE.parents[1]/'service_check.mk',
                    f'CHECK_SOURCE={HERE / "check.c"}', f'CHECK_LIB={lib}', f'CHECK_OUT={exe}', exe],
                   cwd=args.stock_build, check=True)
    records = b''.join(struct.pack('>BBI',ord(op),fail,len(v))+v for op,fail,v in controls(args.clips))
    subprocess.run([exe], input=records, check=True)
