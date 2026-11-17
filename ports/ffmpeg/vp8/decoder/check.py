"""Compare both registered VP8 software decoders with FFmpeg and the WebM conformance pictures."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess


def pictures(data):
    position = int.from_bytes(data[6:8], 'little')
    width = height = 0
    while position < len(data):
        size = int.from_bytes(data[position:position + 4], 'little')
        frame = memoryview(data)[position + 12:position + 12 + size]
        key = not (frame[0] & 1)
        if key:
            width = int.from_bytes(frame[6:8], 'little') & 0x3fff
            height = int.from_bytes(frame[8:10], 'little') & 0x3fff
        yield key, bool(frame[0] & 16), width, height
        position += 12 + size


def pixels(build, decoder, sample):
    return subprocess.check_output([build / 'ffmpeg', '-v', 'error', '-xerror', '-nostdin',
                                    '-threads', '1', '-c:v', decoder, '-i', sample,
                                    '-noautoscale', '-fps_mode', 'passthrough', '-f', 'rawvideo',
                                    '-c:v', 'rawvideo', '-pix_fmt', 'yuv420p', 'pipe:1'])


def compare(sample, stock, checked):
    frames = list(pictures(sample.read_bytes()))
    expected = [line.split()[0] for line in sample.with_suffix('.ivf.md5').read_text().splitlines()]
    visible = [(w, h) for _, show, w, h in frames if show]
    if len(visible) != len(expected):
        raise ValueError(f'{sample.name}: {len(visible)} visible frames, {len(expected)} references')
    reference = pixels(stock, 'vp8', sample)
    start = 0
    for i, ((w, h), digest) in enumerate(zip(visible, expected)):
        end = start + w*h + 2*((w+1)//2)*((h+1)//2)
        if hashlib.md5(reference[start:end]).hexdigest() != digest:
            raise ValueError(f'{sample.name}: reference picture {i} differs from published frame')
        start = end
    if start != len(reference):
        raise ValueError(f'{sample.name}: reference output extent differs')
    for decoder in ('vp8', 'vp8_vive'):
        if pixels(checked, decoder, sample) != reference:
            raise ValueError(f'{sample.name}: {decoder} pixels differ')
    return sample.name, dict(packets=len(frames), visible=len(visible), bytes=len(reference))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stock', required=True, type=Path)
    p.add_argument('--checked', required=True, type=Path)
    p.add_argument('--vectors', required=True, type=Path, help='WebM VP8 test vectors and .ivf.md5 files')
    p.add_argument('--report', type=Path)
    args = p.parse_args()
    inputs = sorted(args.vectors.glob('*.ivf'))
    if not inputs:
        p.error(f'no IVF streams in {args.vectors}')
    with ThreadPoolExecutor() as pool:
        result = dict(pool.map(lambda file: compare(file, args.stock.resolve(), args.checked.resolve()), inputs))
    if args.report:
        args.report.write_text(json.dumps(result, indent=2) + '\n')
    print(f'{len(result)} streams, {sum(row["packets"] for row in result.values())} packets, '
          f'{sum(row["visible"] for row in result.values())} visible pictures, '
          f'{sum(row["bytes"] for row in result.values())} bytes in each decoder')


if __name__ == '__main__':
    main()
