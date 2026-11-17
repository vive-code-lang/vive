"""Compare registered YUVA histogram pictures and timestamps with stock FFmpeg."""
import argparse
from pathlib import Path
import struct
import subprocess
import tempfile


def samples(count, channels, edge):
    output = bytearray()
    for i in range(count):
        for channel in range(channels):
            segment = (i // 157 + channel) % 5
            x = (0.0, ((i * 31 + 7 * channel) % 151 - 73) / 71.0,
                 1.0 if channel & 1 else -1.0, (i % 17 - 8) / 8192.0,
                 ((i // 7 + channel) % 13 - 6) / 6.0)[segment]
            if edge == 'spill' and channel == channels - 1:
                x = -abs(x)
            if edge == 'ieee' and i % 173 == 0:
                raw = (0x7fc00013, 0x80000000, 0x7f800000, 0x00000013)[(i // 173 + channel) % 4]
                output.extend(struct.pack('<I', raw))
            else:
                output.extend(struct.pack('<f', x))
    return output


def render(exe, source, channels, rate, step, options, muxer):
    graph = (f"[0:a]aformat=fltp,asetnsamples=n={step}:p=0,"
             f"asetpts='PTS+73+41*gte(N,577)',ahistogram={options}[v]")
    return subprocess.run([exe, '-nostdin', '-v', 'error', '-copyts', '-filter_complex_threads', '1',
                           '-f', 'f32le', '-ar', str(rate), '-ac', str(channels), '-i', source,
                           '-filter_complex', graph, '-map', '[v]', '-c:v', 'rawvideo', '-threads:v', '1',
                           '-pix_fmt', 'yuva444p', '-fps_mode', 'passthrough', '-enc_time_base:v', 'filter',
                           '-f', muxer, 'pipe:1'], capture_output=True)


def compare(stock, selected):
    cases = (
        (1, 8000, 2929, 83, 45, 23, 'r=40:scale=lin:rheight=0', ''),
        (2, 11025, 6071, 171, 39, 28, 'r=30000/1001:dmode=separate:scale=log:rheight=0.51', 'ieee'),
        (6, 8000, 4521, 77, 51, 19, 'r=59:dmode=separate:scale=sqrt:ascale=lin:hmode=sign:slide=scroll:acount=3', ''),
        (2, 8000, 3691, 911, 32, 7, 'r=61:dmode=separate:scale=cbrt:hmode=sign:acount=0:rheight=1', 'spill'),
        (1, 8000, 3849, 231, 31, 6, 'r=80:scale=rlog:ascale=lin:hmode=sign:slide=scroll:acount=-1:rheight=0.6', 'ieee'),
        (3, 16000, 2173, 151, 37, 1, 'r=63:dmode=separate:scale=rlog:acount=100:rheight=0', ''),
        (4, 8000, 1843, 91, 1, 13, 'r=65:ascale=log:hmode=sign:scale=cbrt:acount=1:rheight=0.71', ''),
        (2, 8000, 47, 73, 37, 5, 'r=25:ascale=lin:scale=sqrt:acount=3:rheight=1', ''),
    )
    images = streams = 0
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / 'audio.f32'
        for channels, rate, count, step, w, h, options, edge in cases:
            source.write_bytes(samples(count, channels, edge))
            options = f's={w}x{h}:{options}'
            for muxer in ('rawvideo', 'framecrc'):
                results = [render(exe, source, channels, rate, step, options, muxer) for exe in (stock, selected)]
                for result in results:
                    if result.returncode:
                        raise RuntimeError(f'{options} {muxer} exit {result.returncode}: {result.stderr[-700:]!r}')
                a, b = (result.stdout for result in results)
                if a != b:
                    i = next((i for i, (u, v) in enumerate(zip(a, b)) if u != v), min(len(a), len(b)))
                    raise ValueError(f'{options} {muxer} at byte {i}: {a[i:i+10]!r} / {b[i:i+10]!r}')
                if muxer == 'rawvideo':
                    if not a or len(a) % (4 * h * w):
                        raise ValueError(f'{options}: partial picture')
                    images += len(a) // (4 * h * w)
                streams += 1
        source.write_bytes(samples(37, 1, ''))
        for options in ('scale=bogus', 's=0x17', 'acount=101'):
            a, b = (render(exe, source, 1, 8000, 17, options, 'rawvideo') for exe in (stock, selected))
            if not a.returncode or a.returncode != b.returncode or a.stdout or b.stdout:
                raise ValueError(f'{options}: different refusal')
    print(f'ahistogram: {images} exact YUVA444P pictures, {streams} raw/CRC streams and three refusals')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('stock', type=Path)
    p.add_argument('selected', type=Path)
    p.add_argument('--native', action='store_true')
    args = p.parse_args()
    compare(args.stock, args.selected)
    if args.native:
        from avfilter.visualize_ahistogram.check_api import compare_held
        compare_held(args.stock, args.selected)
