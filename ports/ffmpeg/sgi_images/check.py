#!/usr/bin/env python3
"""Compare registered SGI packets and active frame bytes against stock FFmpeg."""
import argparse
import random
import shlex
import subprocess
import tempfile
from pathlib import Path


FORMATS = (
    ('gray', 1, 1), ('gray16le', 1, 2), ('gray16be', 1, 2),
    ('rgb24', 3, 1), ('rgb48le', 3, 2), ('rgb48be', 3, 2),
    ('rgba', 4, 1), ('rgba64le', 4, 2), ('rgba64be', 4, 2),
)


def image(width, channels, unit, fmt):
    """Exercise isolated pairs, 127-sample boundaries and wide repeat tiles."""
    rng = random.Random(65)
    data = bytearray()
    for y in range(7):
        for x in range(width):
            for plane in range(channels):
                if y == 0:
                    sample = rng.randrange(1 << (8 * unit))
                elif y == 1:
                    sample = plane + 23
                elif y == 2:
                    sample = ((x // (1, 2, 3, 7)[plane]) % 3 + plane) * 5
                elif y == 3:
                    sample = (0, 1, 1, 0, 1, 2, 2, 2, 2)[x % 9] + plane
                else:
                    sample = (x // (124 + y) + 7 * (x // (123 + y)) + 11 * plane) % 127
                data.extend(sample.to_bytes(unit, 'little' if fmt.endswith('le') else 'big'))
    return data


def run(binary, arguments, data):
    return subprocess.run([binary, '-nostdin', '-v', 'error', *arguments], input=data,
                          stdout=subprocess.PIPE, check=True).stdout


def decode(ffmpeg, packet):
    return run(ffmpeg, ['-f', 'image2pipe', '-frame_size', str(len(packet)), '-c:v', 'sgi', '-i', 'pipe:0',
                        '-frames:v', '1', '-threads', '1', '-c:v', 'rawvideo', '-f', 'rawvideo', 'pipe:1'], packet)


def encode(ffmpeg, data, fmt, width, rle, flip=False):
    return run(ffmpeg, ['-f', 'rawvideo', '-pixel_format', fmt, '-video_size', f'{width}x7', '-i', 'pipe:0',
                        '-frames:v', '1', *(['-vf', 'vflip'] if flip else []), '-threads', '1',
                        '-c:v', 'sgi', '-rle', str(rle), '-f', 'image2pipe', 'pipe:1'], data)


def ownership(build):
    lines = (build / 'ffbuild/config.mak').read_text().splitlines()
    config = dict(line.split('=', 1) for line in lines if '=' in line and ':=' not in line)
    with tempfile.TemporaryDirectory() as tmp:
        probe = Path(tmp) / 'actors'
        subprocess.run([*shlex.split(config['CC']), '-O2', '-I', build, '-I', config['SRC_PATH'],
                        Path(__file__).with_name('actors.c').resolve(), build / 'libavcodec/libavcodec.a',
                        build / 'libavutil/libavutil.a', *shlex.split(config['LDFLAGS']),
                        *shlex.split(config['EXTRALIBS-avcodec']), *shlex.split(config['EXTRALIBS-avutil']),
                        '-o', probe], cwd=build, check=True)
        subprocess.run([probe], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stock', type=Path, required=True, help='stock FFmpeg build directory')
    parser.add_argument('--vive', type=Path, required=True, help='checked FFmpeg build directory')
    parser.add_argument('--samples', type=Path, help='directory of original SGI images')
    args = parser.parse_args()
    stock, checked = args.stock.resolve() / 'ffmpeg', args.vive.resolve() / 'ffmpeg'
    count = 0
    for fmt, channels, unit in FORMATS:
        for width in (1, 2, 127, 128, 259):
            data = image(width, channels, unit, fmt)
            pitch = width * channels * unit
            flipped = b''.join(data[y*pitch:(y+1)*pitch] for y in reversed(range(7)))
            for rle in (0, 1):
                expected = encode(stock, data, fmt, width, rle)
                actual = encode(checked, data, fmt, width, rle)
                assert actual == expected, ('encode', fmt, width, rle)
                assert decode(checked, actual) == decode(stock, expected), ('decode', fmt, width, rle)
                assert encode(checked, data, fmt, width, rle, flip=True) == encode(stock, flipped, fmt, width, rle), (
                    'negative stride', fmt, width, rle)
                count += 1
    print(f'{count} encoded packets, {count} decoded frames and {count} flipped encodes matched', flush=True)
    if args.samples:
        files = sorted(args.samples.glob('*.sgi'))
        if not files:
            raise ValueError(f'No .sgi files in {args.samples}')
        for path in files:
            packet = path.read_bytes()
            assert decode(stock, packet) == decode(checked, packet), path.name
        print(f'{len(files)} original SGI images matched', flush=True)
    ownership(args.vive.resolve())


if __name__ == '__main__':
    main()
