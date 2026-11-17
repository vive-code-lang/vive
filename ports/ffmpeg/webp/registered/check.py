"""Compare the registered WebP callbacks on whole AVPackets, metadata and native frame bytes."""
import argparse
import io
import json
import random
import shlex
import struct
import subprocess
import sys
from pathlib import Path

from PIL import Image, features

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from decode_fixtures import Bits, malformed, normal, packet as lossless_packet, riff, riff_chunk, simple, valid

STILLS = ('rgb_q80', 'rgba_q80', 'rgb_lossless', 'rgba_lossless', 'rgb_lena_lossless', 'dual_transform')
ANIMATIONS = ('anim', 'anim_rgb_yuv', 'anim_yuv_rgb')
FATE = ('webp-rgb-lossless', 'webp-rgb-lena-lossless', 'webp-rgb-lena-lossless-rgb24',
        'webp-rgba-lossless', 'webp-rgb-lossless-palette-predictor', 'webp-rgb-lossy-q80',
        'webp-rgba-lossy-q80', 'exif-image-webp')

def compile_observer(build, output, link):
    flags = dict(line.split('=', 1) for line in (build / 'ffbuild/config.mak').read_text().splitlines() if '=' in line)
    libs = ('avcodec', 'swresample', 'avutil')
    command = [flags['CC'], '-O2', '-I', build, '-I', build / 'src', HERE / 'observe.c',
               '-o', output, *shlex.split(flags['LDFLAGS']), '-L', link, *(build / ('lib' + lib) / ('lib' + lib + '.a') for lib in libs)]
    for lib in libs:
        command.extend(shlex.split(flags['EXTRALIBS-' + lib]))
    subprocess.run(command, check=True)

def chunks(source):
    at = 12
    while at + 8 <= len(source):
        kind, size = struct.unpack_from('<4sI', source, at)
        yield kind, source[at + 8:at + 8 + size]
        at += 8 + size + (size & 1)

def corpus(samples):
    for name in STILLS + ANIMATIONS:
        yield 'fate', name, (samples / (name + '.webp')).read_bytes()
    yield 'exif', 'image_small', (samples.parent / 'exif/image_small.webp').read_bytes()
    for name, data in valid():
        yield 'prefix', name, data
    for name, data in malformed():
        yield 'malformed-prefix', name, data

    # Partially populated prefix tables also occur in streams accepted by
    # FFmpeg. Observe both a populated code and an empty first/second lookup.
    for width in (2, 3, 9, 12):
        for code in (0, 1, 2, (1 << width)-1):
            bits = Bits()
            bits.put(0, 3)
            normal(bits, {0: width, 1: width})
            for symbol in (0, 0, 255, 0):
                simple(bits, [symbol])
            for _ in range(4):
                bits.prefix(code, width)
            yield 'partial-prefix', f'{width}-{code}', lossless_packet(bits, 2, 2)

    for i in range(48):
        w, h = ((1, 1), (4, 13), (17, 21), (97, 45))[i % 4]
        mode = 'RGBA' if i % 3 else 'RGB'
        source = Image.frombytes(mode, (w, h), random.Random(i).randbytes(w*h*len(mode)))
        output = io.BytesIO()
        source.save(output, 'WEBP', lossless=bool(i % 2), quality=i*7 % 100+1, method=i % 7)
        yield 'libwebp', str(i), output.getvalue()

    vp8 = dict(chunks((samples / 'rgb_q80.webp').read_bytes()))[b'VP8 ']
    vp8l = dict(chunks((samples / 'rgb_lossless.webp').read_bytes()))[b'VP8L']
    extended = riff_chunk(b'VP8X', bytes.fromhex('3c 00 00 00 0b 00 00 07 00 00'))
    exif = riff_chunk(b'EXIF', bytes.fromhex('4949 2a00 08000000 0100 1201 0300 01000000 06000000 00000000'))
    profile = riff_chunk(b'ICCP', b'odd-profile')
    for kind, payload in ((b'VP8 ', vp8), (b'VP8L', vp8l)):
        frame = riff_chunk(kind, payload)
        suffix = kind.decode().strip()
        for name, parts in [
            ('metadata-before', [profile, exif, frame]), ('metadata-after', [frame, profile, exif]),
            ('repeated-metadata', [profile, profile, frame, exif, exif]),
            ('unknown', [riff_chunk(b'JUNK', b'x', 7), frame, riff_chunk(b'ANIM', b'word'),
                         riff_chunk(b'ANMF', b'f'), riff_chunk(b'XMP ', b'xyz')]),
            ('repeated-image', [frame, frame]), ('trailing-junk', [frame, b'incomplete header']),
            ('late-canvas', [frame, extended]), ('double-canvas', [extended, extended, frame]),
            ('canvas-mismatch', [riff_chunk(b'VP8X', bytes(10)), frame]),
        ]:
            yield 'riff', name + '-' + suffix, riff(parts)
        packet = riff([frame])
        for extent in (0, 4, 15, 17, 49, 247):
            yield 'riff', f'extent-{extent}-{suffix}', b'RIFF' + struct.pack('<I', extent) + packet[8:]

    for filt in range(4):
        for upper in (0, 0x80):
            alpha = riff_chunk(b'ALPH', bytes([filt << 2 | upper]) + bytes(range(96)))
            yield 'alpha', f'raw-{filt}-{upper}', riff([extended, alpha, riff_chunk(b'VP8 ', vp8)])
    for version in range(8):
        payload = bytes([(vp8[0] & 0xf1) | version << 1]) + vp8[1:]
        yield 'vp8', f'profile-{version}', riff([riff_chunk(b'VP8 ', payload)])

    # Exhaust the control and coefficient partitions independently in a
    # multirow frame. Stock exposes only the prefix written by its row job.
    for w, h in ((65, 193), (97, 257)):
        image = Image.frombytes('RGB', (w, h), random.Random(w).randbytes(w*h*3))
        stream = io.BytesIO()
        image.save(stream, 'WEBP', quality=63)
        data = dict(chunks(stream.getvalue()))[b'VP8 ']
        tag = int.from_bytes(data[:3], 'little')
        size = tag >> 5
        for keep in (1, 2, 3, 5, 8, 14, 20, 40, size//2, size-3, size):
            header = ((keep << 5) | (tag & 31)).to_bytes(3, 'little')
            cut = header + data[3:10+keep] + data[10+size:]
            yield 'row-recovery', f'control-{w}-{keep}', riff([riff_chunk(b'VP8 ', cut)])
        for keep in (1, 2, 5, 14, 40, 400, (len(data)-10-size)//4):
            yield 'row-recovery', f'coeff-{w}-{keep}', riff([riff_chunk(b'VP8 ', data[:10+size+keep])])

    for name in ('rgb_q80', 'rgb_lossless', 'dual_transform', 'rgba_lossless'):
        kind, data = next((k, s) for k, s in chunks((samples / (name + '.webp')).read_bytes()) if k in (b'VP8 ', b'VP8L'))
        cut = {i*len(data)//20 for i in range(1, 21)} | set(range(len(data)-12, len(data)))
        for n in sorted(cut):
            yield 'truncation', f'{name}-{n}', riff([riff_chunk(kind, data[:n])])
        rand = random.Random(501)
        for i in range(24):
            copy = bytearray(data)
            at = rand.randrange(10 if kind == b'VP8 ' else 5, len(copy))
            copy[at] ^= 1 << rand.randrange(8)
            yield 'bit-change', f'{name}-{i}-{at}', riff([riff_chunk(kind, copy)])

def stats(blob):
    stream = io.BytesIO(blob)
    frames = pixels = metadata = 0
    for line in iter(stream.readline, b''):
        if not line.startswith(b'frame '):
            continue
        sides, size = map(int, line.split()[-2:])
        frames += 1
        metadata += sides
        for _ in range(sides):
            length = int(stream.readline().split()[-1])
            assert len(stream.read(length)) == length
        tags = int(stream.readline().split()[-1])
        metadata += tags
        for _ in range(tags):
            _, key, value = stream.readline().split()
            length = int(key) + int(value)
            assert len(stream.read(length)) == length
        assert len(stream.read(size)) == size
        pixels += size
    return frames, pixels, metadata

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('stock-build', 'checked-build', 'link', 'samples', 'out'):
        parser.add_argument('--' + name, type=Path, required=True)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    probes = []
    fate = {}
    for name, build in [('stock', args.stock_build), ('checked', args.checked_build)]:
        exe = args.out / ('observe-' + name)
        compile_observer(build, exe, args.link)
        probes.append(exe)
        for full in FATE:
            status = (build / 'tests/data/fate' / (full + '.rep')).read_text().split(':')[1]
            if status != '0':
                raise RuntimeError(f'{name} {full}: FATE exit {status}')
            fate.setdefault(name, []).append(full)

    totals = dict(comparisons=0, frames=0, native_bytes=0, metadata_entries=0)
    groups = {}
    def compare(group, name, paths, threads=1, loop=0, skip=0, fill=False):
        renders = [subprocess.run([exe, str(threads), str(loop), str(skip), str(int(fill)), *paths],
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True).stdout for exe in probes]
        if renders[0] != renders[1]:
            raise AssertionError(f'{group}/{name}: {paths} differed on {threads} threads, skip {loop}/{skip}')
        frames, pixels, metadata = stats(renders[0])
        if group == 'fate' and frames != int(name in STILLS):
            raise AssertionError(f'{name} produced {frames} frames')
        if group == 'riff' and 'metadata' in name and not metadata:
            raise AssertionError(f'{name} exposed no metadata')
        totals['comparisons'] += 1
        totals['frames'] += frames
        totals['native_bytes'] += pixels
        totals['metadata_entries'] += metadata
        groups[group] = groups.get(group, 0) + 1

    saved = {}
    for group, name, packet in corpus(args.samples):
        path = args.out / f'{group}-{name}.webp'
        path.write_bytes(packet)
        saved[group, name] = path
        compare(group, name, [path], fill=(group == 'row-recovery'))
    # Stock leaves missing raw alpha residuals in the caller's frame. Use
    # deterministic allocation contents to observe exactly which bytes survive.
    kind, vp8 = next(chunks((args.samples / 'rgb_q80.webp').read_bytes()))
    for filt in range(4):
        path = args.out / f'short-alpha-{filt}.webp'
        path.write_bytes(riff([riff_chunk(b'ALPH', bytes([filt << 2]) + bytes(range(25))),
                               riff_chunk(kind, vp8)]))
        compare('short-alpha', str(filt), [path], fill=True)
    stream = [saved['alpha', 'raw-3-0'], saved['fate', 'rgb_lena_lossless'], saved['libwebp', '16'],
              saved['riff', 'metadata-after-VP8L']]
    for threads in (1, 4):
        for loop, skip in [(0, 0), (48, 0), (0, 48)]:
            compare('mixed-stream', 'mixed geometry and metadata', stream, threads, loop, skip)
    record = dict(ffmpeg='8.1.1', libwebp=features.version('webp'), fate=fate, groups=groups, **totals)
    (args.out / 'result.json').write_text(json.dumps(record, indent=2) + '\n')
    print(json.dumps(totals))

if __name__ == '__main__':
    main()
