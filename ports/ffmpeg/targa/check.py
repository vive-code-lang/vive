#!/usr/bin/env python3
"""Compare registered Targa and CineWave packets, pixels, palettes and return values."""
import argparse
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
import os
import random
import shlex
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REQUEST, RESULT = struct.Struct('=6I'), struct.Struct('=9i')


@dataclass
class Case:
    name: str
    mode: int
    width: int
    height: int
    data: bytes
    bits: int = 0
    flags: int = 0
    success: bool = True
    undefined: tuple = ()

    def wire(self):
        return REQUEST.pack(self.mode, self.bits, self.width, self.height, self.flags, len(self.data)) + self.data


def header(w, h, bits, kind=2, flags=32, pal=0, first=0, count=0, cbits=0, idlen=0):
    return struct.pack('<BBBHHBHHHHBB', idlen, pal, kind, first, count, cbits, 0, 0, w, h, bits, flags)


def cases():
    rng = random.Random(216)
    for bits, kind in [(8, 1), (8, 3), (15, 2), (16, 2), (24, 2), (32, 2)]:
        depth = (bits + 1) // 8
        for h in (1, 2, 3, 5, 8, 11):
            w = 5
            size = w * h
            pixels = rng.randbytes(size * depth)
            repeated = rng.randbytes(depth)
            for flags in range(0, 256, 16):
                # The first run ends in the middle of a row and crosses the next
                # one when height permits. The second packet carries literals.
                count = min(size - 1, 8)
                rle = bytes((127 + count,)) + repeated + bytes((size - count - 1,)) + pixels[count * depth:]
                for rle_on, stream in ((0, pixels), (8, rle)):
                    name = f'orientation/{bits}/{kind}/{w}x{h}/{flags}/{rle_on}'
                    yield Case(name, 0, 0, 0, header(w, h, bits, kind | rle_on, flags) + stream,
                               flags=(flags >> 4) & 1)
    for cbits in (15, 16, 24, 32):
        colors = rng.randbytes(7 * ((cbits + 1) // 8))
        for kind, bits in ((1, 8), (2, 24)):
            p = bytes(range(6 * ((bits + 1) // 8)))
            yield Case(f'palette/{bits}/{cbits}', 0, 0, 0,
                       header(3, 2, bits, kind, pal=1, first=219, count=7, cbits=cbits, idlen=2) +
                       b'id' + colors + p)
    yield Case('palette/ignored', 0, 0, 0, header(2, 1, 24, first=65535, count=65535, cbits=7) + b'abcdef')
    yield Case('header/unknown-kind', 0, 0, 0, header(1, 1, 8, 127) + b'\x80\x7f')
    yield Case('header/seventeen', 0, 0, 0, header(1, 1, 8, 0)[:17], success=False)
    yield Case('header/nodata', 0, 0, 0, header(2, 2, 8, 8), success=False)
    yield Case('rle/short-literal', 0, 0, 0, header(3, 2, 24, 10, 16) + b'\x05abcdef')
    # The final byte of the temporary repeat sample in upstream C is uninitialized.
    # Check all supplied bytes, FFmpeg status and metadata. Vive defines the tail as zero.
    yield Case('rle/short-repeat', 0, 0, 0, header(3, 1, 24, 10) + b'\x82xy',
               undefined=(2, 5, 8))
    yield Case('rle/absent-repeat', 0, 0, 0, header(2, 1, 16, 10) + b'\x81', undefined=tuple(range(4)))
    for flags in (0, 96, 176, 240):
        body = b'\xff' + rng.randbytes(3) + b'\x7f' + rng.randbytes(128 * 3) + b'\xa0' + rng.randbytes(3)
        yield Case(f'rle/full-packets/{flags}', 0, 0, 0, header(17, 17, 24, 10, flags) + body)
    yield Case('invalid/encoder-width', 2, 65536, 1, b'', 40, success=False)
    yield Case('encode/max-width', 2, 65535, 1, bytes([71]) * 65535, 40, flags=2)
    for length in range(1, 17):
        yield Case(f'invalid/header/{length}', 0, 0, 0, header(1, 1, 24)[:length], success=False)
    bad = {
        'palette-count': header(1, 1, 8, pal=1, first=255, count=2, cbits=16) + bytes(5),
        'palette-entry': header(1, 1, 8, pal=1, count=1, cbits=4) + bytes(2),
        'palette-short': header(1, 1, 8, pal=1, count=2, cbits=32) + bytes(4),
        'raw-after-palette': header(3, 2, 24, pal=1, count=5, cbits=24) + bytes(18),
        'id': header(2, 2, 8, idlen=99),
        'depth': header(1, 1, 12), 'dimensions': header(0, 2, 32),
        'raw-short': header(2, 2, 24) + bytes(11), 'missing-rle-command': header(1, 2, 32, 10),
        'rle-overrun': header(1, 1, 8, 11) + b'\x81x',
        'rle-too-few': header(2, 1, 8, 11) + b'\x80x',
    }
    for key, image in bad.items():
        yield Case('invalid/' + key, 0, 0, 0, image, success=False)

    for w in (1, 2, 3, 4, 5, 6, 127, 128, 129, 257, 413):
        for fmt in (8, 16, 24, 32, 40):
            depth = 1 if fmt == 40 else fmt // 8
            palette = b''
            if fmt == 8:
                palette = b''.join(struct.pack('=I', (0xff000000 | k * 65793) if w & 1 else k * 16843009)
                                   for k in range(256))
            for style in ('noise', 'solid', 'runs'):
                h = 3
                if style == 'noise':
                    pixels = rng.randbytes(w * h * depth)
                elif style == 'solid':
                    pixels = rng.randbytes(depth) * (w * h)
                else:
                    # Alternating isolated pairs and longer runs exercises FFmpeg's
                    # 8-bit lookahead plus the 127-pixel cut in the writer.
                    pattern = [4, 5, 5, 6, 4, 7, 7, 7] + [9] * 129
                    pixels = b''.join(bytes([pattern[k % len(pattern)]]) * depth for k in range(w * h))
                for flags in range(4):
                    yield Case(f'encode/{fmt}/{w}/{style}/{flags}', 2, w, h, pixels + palette, fmt, flags)
    for w in range(1, 14):
        for h in (1, 3):
            data = rng.randbytes(((w + 3) & ~3) * 4 * h)
            for flags in range(2):
                yield Case(f'y216/{w}/{h}/{flags}', 1, w, h, data, flags=flags)
            yield Case(f'invalid/y216/{w}/{h}', 1, w, h, data[:-1], success=False)


def build_probe(build, out):
    lines = (build / 'ffbuild/config.mak').read_text().splitlines()
    config = dict(line.split('=', 1) for line in lines if '=' in line and ':=' not in line)
    source = Path(config['SRC_PATH'])
    libs = [build / 'libavcodec/libavcodec.a', build / 'libavutil/libavutil.a']
    subprocess.run([*shlex.split(config['CC']), '-O2', '-I', str(build), '-I', str(source),
                    HERE / 'probe.c', *libs, *shlex.split(config['LDFLAGS']),
                    *shlex.split(config['EXTRALIBS-avcodec']), *shlex.split(config['EXTRALIBS-avutil']),
                    '-o', out], check=True, cwd=build)


def results(binary, data):
    output = subprocess.run([binary], input=data, stdout=subprocess.PIPE, check=True).stdout
    at = 0
    while at < len(output):
        result = RESULT.unpack_from(output, at)
        at += RESULT.size
        messages = output[at:at + result[-2]]
        at += result[-2]
        yield result[:-2] + (messages, result[-1]), output[at:at + result[-1]]
        at += result[-1]


def check(stock, vive, samples=None):
    fixtures = list(cases())
    if samples:
        names = 'CBW8 CCM8 CTC16 CTC24 CTC32 UBW8 UCM8 UTC16 UTC24 UTC32'.split()
        originals = [samples / 'targa-conformance' / (name + '.TGA') for name in names]
        originals.append(samples / 'targa/lena-top-to-bottom.tga')
        for file in originals:
            fixtures.append(Case('fate/' + file.stem, 0, 0, 0, file.read_bytes()))
    data = b''.join(case.wire() for case in fixtures)
    reference = results(stock, data)
    candidate = results(vive, data)
    counts = Counter()
    for case, (original, old), (new, actual) in zip(fixtures, reference, candidate, strict=True):
        if (original[0] == 0) != case.success:
            raise AssertionError(f'{case.name}: fixture expected success={case.success}, stock returned {original}')
        if original != new:
            raise AssertionError(f'{case.name}: stock {original}, Vive {new}')
        if case.undefined:
            patched = bytearray(old)
            for index in case.undefined:
                assert actual[index] == 0, (case.name, index)
                patched[index] = 0
            old = patched
        if old != actual:
            i = next(i for i, (a,b) in enumerate(zip(old, actual)) if a != b)
            raise AssertionError(f'{case.name}: offset {i}, stock {old[i:i+12]!r}, Vive {actual[i:i+12]!r}')
        if case.mode == 2 and case.success:
            assert actual.endswith(bytes(8) + b'TRUEVISION-XFILE.\0'), case.name
        counts[case.name.partition('/')[0]] += 1
    print(f'{sum(counts.values())} matching registered calls: ' +
          ', '.join(f'{k}={v}' for k, v in sorted(counts.items())))


def build_pair(work, archive, cc, jobs):
    sys.path.insert(0, str(HERE.parent))
    from targa.build import library
    from upstream.build import prepare
    work.mkdir(parents=True, exist_ok=True)
    core = HERE.parents[2] / 'core'
    link = work / 'lib'
    library(link, core / '.lake/build/bin/nativeC', cc, core / 'runtime')
    flags = ['--cc=' + cc, '--disable-everything', '--disable-autodetect', '--disable-programs',
             '--disable-doc', '--disable-debug', '--disable-network', '--disable-avdevice', '--disable-avfilter',
             '--disable-avformat', '--disable-swresample', '--disable-swscale',
             '--enable-decoder=targa,targa_y216', '--enable-encoder=targa']
    builds = []
    for name in ('stock', 'vive'):
        source, build = work / ('src-' + name), work / name
        prepare(source, archive)
        options = list(flags)
        if name == 'vive':
            patch = HERE / 'ffmpeg.patch'
            if subprocess.run(['git', 'apply', '--reverse', '--check', patch], cwd=source, capture_output=True).returncode:
                subprocess.run(['git', 'apply', patch], cwd=source, check=True)
            options += ['--enable-libvive-targa', '--extra-cflags=-I' + str(link / 'include'),
                        '--extra-ldflags=-L' + str(link)]
        build.mkdir(exist_ok=True)
        subprocess.run([source / 'configure', *options], cwd=build, check=True)
        subprocess.run(['make', f'-j{jobs}', 'libavcodec/libavcodec.a', 'libavutil/libavutil.a'],
                       cwd=build, check=True)
        builds.append(build)
    return builds


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stock-build', type=Path)
    parser.add_argument('--vive-build', type=Path)
    parser.add_argument('--archive', type=Path, help='Pinned FFmpeg codeload archive for fresh builds')
    parser.add_argument('--work', type=Path, help='Keep the two FFmpeg builds under this directory')
    parser.add_argument('--fate-samples', type=Path, help='Also decode the pinned Targa FATE input files')
    parser.add_argument('--cc', default=os.environ.get('CC', 'clang'))
    parser.add_argument('-j', '--jobs', type=int, default=os.cpu_count())
    args = parser.parse_args()
    if args.archive and args.work:
        builds = build_pair(args.work.resolve(), args.archive.resolve(), args.cc, args.jobs)
    elif args.stock_build and args.vive_build:
        builds = (args.stock_build.resolve(), args.vive_build.resolve())
    else:
        parser.error('supply --archive and --work, or --stock-build and --vive-build')
    with tempfile.TemporaryDirectory() as tmp:
        stock, vive = Path(tmp)/'stock', Path(tmp)/'vive'
        build_probe(builds[0], stock)
        build_probe(builds[1], vive)
        check(stock, vive, args.fate_samples)
