#!/usr/bin/env python3
"""Compare registered XBM callbacks, decoded bytes, source text and diagnostics."""
import argparse
from dataclasses import dataclass
from pathlib import Path
import random
import shlex
import struct
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
REQUEST, RESULT = struct.Struct('=5I'), struct.Struct('=7i')


@dataclass
class Case:
    name: str
    encode: bool
    width: int
    height: int
    flags: int
    data: bytes
    success: bool

    def wire(self):
        return REQUEST.pack(self.encode, self.width, self.height, self.flags, len(self.data)) + self.data


def cases(samples):
    rng = random.Random(0x58424d)
    for w in (1, 7, 8, 9, 16, 17, 671, 672, 673, 1345):
        for h in (1, 3):
            data = rng.randbytes(((w + 7) // 8) * h)
            for negative in (0, 1):
                yield Case(f'encode/{w}x{h}/{negative}', True, w, h, negative, data, True)
    headers = [
        b'#define test_width 17\n#define test_height 2\nstatic short test_bits[] = ',
        b'(_widthjunk +17 junk_height\t\n+2 ignore( before brace) ',
        b'_height 2 _height 3 _width +0017 ',
        b'_width -!+17 _height 2 ',
        b'_width 4294967313 _height 2 ',
    ]
    for i, head in enumerate(headers):
        for j, body in enumerate((b'{0xA0F2,$3,0x11ff,$d}', b'{$A,$B0,$c, $d,$e,$f}',
                                  b'(x12ff $a, xC045 $1', b'{x12345,xA~xFEDC$x1',
                                  b'{unusedXxx01,x2345,x67 $89AB', b'{x12ff,$e0,x1eA2,$fD\0junk')):
            # A lower-case x with no following digit is an error, even inside a word.
            valid = j not in (3, 4)
            for flags in (0, 1):
                yield Case(f'text/{i}/{j}/{flags}', False, 0, 0, flags, head + body, valid)
    if samples:
        original = sorted(samples.glob('*.xbm'))
        if not original:
            raise ValueError(f'No .xbm files in {samples}')
        for p in original:
            for flags in (0, 1):
                yield Case(f'upstream/{p.name}/{flags}', False, 0, 0, flags, p.read_bytes(), True)
    malformed = (
        b'_', b'_width', b'_width 8', b'_height 2', b'_width 0 _height 1 { $f',
        b'_width -2 _height 1 { $ff', b'_width 9223372036854775809 _height 1',
        b'_width 16 _height 1 no-delimiter', b'_width 16 _height 1 { $11',
        b'_width 8 _height 1 { xnohex', b'_width 8 _height 1 XAB', b'_width 8 _height 1 {$',
        b'_width 8 _height 1 {x\x00xAB', b'_width\x000 _height 1 {x10',
    )
    for i, data in enumerate(malformed):
        yield Case(f'malformed/{i}', False, 0, 0, 0, data, False)
    for flags in (2, 4):
        yield Case(f'host/{flags}', False, 0, 0, flags, b'_width 8 _height 1 {x5D', False)


def compile_probe(build, binary):
    config = dict(x.split('=', 1) for x in (build / 'ffbuild/config.mak').read_text().splitlines()
                  if '=' in x and ':=' not in x)
    libs = ['avcodec', *config['avcodec_FFLIBS'].split()]
    archives = [build / f'lib{name}/lib{name}.a' for name in libs]
    flags = [flag for name in libs for flag in shlex.split(config[f'EXTRALIBS-{name}'])]
    subprocess.run([*shlex.split(config['CC']), '-O2', '-I', build, '-I', config['SRC_PATH'], HERE / 'probe.c',
                    *archives, *shlex.split(config['LDFLAGS']), *flags, '-o', binary], check=True, cwd=build)


def results(binary, cases):
    output = subprocess.run([binary], input=b''.join(case.wire() for case in cases), stdout=subprocess.PIPE, check=True).stdout
    pos = 0
    for case in cases:
        record = RESULT.unpack_from(output, pos)
        pos += RESULT.size
        length = record[-2] + record[-1]
        yield record, output[pos:pos + length]
        pos += length
    assert pos == len(output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stock', type=Path, required=True)
    parser.add_argument('--vive', type=Path, required=True)
    parser.add_argument('--samples', type=Path)
    args = parser.parse_args()
    fixtures = list(cases(args.samples))
    with tempfile.TemporaryDirectory() as tmp:
        stock, vive = (Path(tmp) / s for s in ('stock', 'vive'))
        compile_probe(args.stock.resolve(), stock)
        compile_probe(args.vive.resolve(), vive)
        for case, expected, actual in zip(fixtures, results(stock, fixtures), results(vive, fixtures), strict=True):
            assert expected == actual, (case.name, expected[0], actual[0], expected[1][:80], actual[1][:80])
            assert (actual[0][0] >= 0) == case.success, (case.name, actual[0])
    print(f'{len(fixtures)} registered XBM cases matched status, dimensions, format, allocation, diagnostic and payload')


if __name__ == '__main__':
    main()
