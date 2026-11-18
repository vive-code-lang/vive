"""Compare FFmpeg's public libvpx codecs against an identically configured stock build."""
import argparse
from array import array
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import shlex
import sys
import tempfile

# Subsampling, bit depth and alpha control the source-plane lengths.
FORMATS = (
    ('yuv420p', 1, 1, 8, False), ('yuva420p', 1, 1, 8, True),
    ('yuv422p', 1, 0, 8, False), ('yuv440p', 0, 1, 8, False),
    ('gbrp', 0, 0, 8, False), ('yuva444p', 0, 0, 8, True),
    ('yuv420p10le', 1, 1, 10, False), ('yuva422p10le', 1, 0, 10, True),
    ('gbrp10le', 0, 0, 10, False), ('yuv440p12le', 0, 1, 12, False),
    ('yuva444p12le', 0, 0, 12, True),
)


def raw_frame(fmt, width=67, height=49, frames=4):
    _, sx, sy, depth, alpha = fmt
    uv = ((width + (1 << sx) - 1) >> sx) * ((height + (1 << sy) - 1) >> sy)
    samples = []
    for frame in range(frames):
        for plane, size in enumerate((width * height, uv, uv, *([width * height] if alpha else []))):
            samples.extend((i * (17 + plane) + i // width * 3 + 57 * plane + 71 * frame) % (1 << depth)
                           for i in range(size))
    if depth == 8:
        return bytes(samples)
    data = array('H', samples)
    if sys.byteorder == 'big':
        data.byteswap()
    return data.tobytes()


def run(build, arguments, data=None):
    return subprocess.run([build / 'ffmpeg', '-hide_banner', '-loglevel', 'error', '-nostdin', *arguments],
                          input=data, capture_output=True)


def same(label, stock, checked):
    if (stock.returncode, stock.stdout) != (checked.returncode, checked.stdout):
        raise RuntimeError(f'{label}: {stock.returncode}/{checked.returncode}, '
                           f'{len(stock.stdout)}/{len(checked.stdout)} bytes\n'
                           f'{stock.stderr.decode(errors="replace")}\n{checked.stderr.decode(errors="replace")}')
    return stock.returncode, len(stock.stdout)


def decode(build, codec, path):
    return run(build, ['-threads', '1', '-c:v', codec, '-i', str(path), '-map', '0:v:0', '-an',
                       '-fps_mode', 'passthrough', '-threads', '1', '-c:v', 'rawvideo', '-f', 'rawvideo', 'pipe:1'])


def heldout(stock, checked, root):
    count = encoded = decoded = 0
    for codec, formats in [('libvpx', FORMATS[:2]), ('libvpx-vp9', FORMATS)]:
        for spec in formats:
            fmt, _, _, _, alpha = spec
            container = 'webm' if alpha else 'ivf'
            name = f'{codec}-{fmt}'
            args = ['-f', 'rawvideo', '-pixel_format', fmt, '-video_size', '67x49', '-framerate', '25', '-i', 'pipe:0',
                    '-threads', '1', '-pix_fmt', fmt, '-c:v', codec, '-b:v', '200k', '-crf', '20', '-deadline',
                    'realtime', '-cpu-used', '6', '-lag-in-frames', '0', '-auto-alt-ref', '0', '-strict',
                    'experimental', '-fflags', '+bitexact', '-flags', '+bitexact', '-f', container, 'pipe:1']
            source = raw_frame(spec)
            baseline, actual = run(stock, args, source), run(checked, args, source)
            rc, size = same(name + ' encode', baseline, actual)
            if rc or not size:
                raise RuntimeError(name + ': ' + baseline.stderr.decode(errors='replace'))
            path = root / (name + '.' + container)
            path.write_bytes(baseline.stdout)
            ref, result = decode(stock, codec, path), decode(checked, codec, path)
            rc, length = same(name + ' decode', ref, result)
            if rc or length != len(source):
                raise RuntimeError(f'{name}: expected {len(source)} decoded bytes, got {length}, status {rc}')
            count += 1
            encoded += size
            decoded += length
    print(f'{count} fresh encodes, {encoded} identical compressed bytes and {decoded} identical decoded bytes')


def public_decoder(build, destination):
    source = Path(__file__).resolve().parent / 'decode/planes.c'
    recipe = ('include ffbuild/config.mak\nprobe:\n\t$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I$(SRC_PATH) '
              + shlex.quote(str(source)) + ' $(LDFLAGS) libavformat/libavformat.a libavcodec/libavcodec.a '
              'libavutil/libavutil.a $(EXTRALIBS-avformat) $(EXTRALIBS-avcodec) $(EXTRALIBS-avutil) '
              '$(EXTRALIBS) -o ' + shlex.quote(str(destination)) + '\n')
    subprocess.run(['make', '-sf', '-', 'probe'], input=recipe, text=True, cwd=build, check=True)
    return destination


def corpus(stock, checked, samples, root):
    stock = public_decoder(stock, root / 'stock-planes')
    checked = public_decoder(checked, root / 'checked-planes')
    jobs = [(codec, p) for family, codec in [('vp8', 'libvpx'), ('vp9', 'libvpx-vp9')]
            for p in sorted((samples / family).rglob('*')) if p.is_file() and p.suffix.lower() in {'.ivf', '.webm'}]
    if not jobs:
        raise ValueError('No VP8/VP9 FATE video inputs found')
    def compare(item):
        codec, path = item
        return same(str(path), subprocess.run([stock, codec, path], capture_output=True),
                    subprocess.run([checked, codec, path], capture_output=True))
    with ThreadPoolExecutor() as pool:
        outcomes = list(pool.map(compare, jobs))
    print(f'{len(jobs)} FATE inputs, {sum(r == 0 for r, _ in outcomes)} completed, '
          f'{sum(n for _, n in outcomes)} identical bytes of exposed frame properties and visible planes')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stock', type=Path, required=True)
    parser.add_argument('--vive', type=Path, required=True)
    parser.add_argument('--samples', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        heldout(args.stock.resolve(), args.vive.resolve(), Path(tmp))
        if args.samples:
            corpus(args.stock.resolve(), args.vive.resolve(), args.samples, Path(tmp))
