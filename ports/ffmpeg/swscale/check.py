"""Compare the checked packed-image kernel to pinned stock FFmpeg's rawvideo pipeline."""
import argparse
import ctypes as ct
import json
import os
from pathlib import Path
import random
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CACHE = ROOT / '.research-cache/ffmpeg'
FORMATS = ('monow', 'monob', 'gray', 'gray16be', 'rgb24', 'rgb48be', 'rgba', 'ya8', 'ya16be')
ORDINARY = [(1, 1), (2, 9), (3, 9), (7, 17), (8, 8), (9, 1), (13, 11), (31, 16),
            (32, 5), (33, 7), (64, 9), (127, 8), (128, 3), (129, 17)]
EXTREMES = (0, 1, 0x7e, 0x7f, 0x80, 0x81, 0xff, 0x100, 0x17f, 0x180, 0x7fff,
            0x8000, 0x807f, 0x8080, 0xfeff, 0xff00, 0xff7f, 0xff80, 0xfffe, 0xffff)
BYTE = ct.c_uint8
WORD = ct.c_uint64
POINTER = ct.POINTER(BYTE)
CANARY = 0xD6


def row_bytes(fmt, width):
    return (width + 7) // 8 if fmt < 2 else width * (1, 2, 3, 6, 4, 2, 4)[fmt - 2]


def compile_exports(compiler, work, source=HERE/'image.vive', image_entry='sws_image_lanes'):
    generated = [HERE/'image_dispatch.c'] if image_entry == 'sws_image_lanes' else []
    for entry in (image_entry, 'sws_row_bytes'):
        src = work / (entry + '.c')
        with src.open('wb') as f:
            subprocess.run([compiler, 'export', source, entry, 'vive_' + entry], stdout=f, check=True)
        generated.append(src)
    return generated


def load_kernel(compiler, cc, work):
    sources = compile_exports(compiler, work)
    lib = work / ('sws.dylib' if sys.platform == 'darwin' else 'sws.so')
    subprocess.run([*shlex.split(cc), '-O3', '-std=c11', '-fPIC', '-shared', '-I', compiler.parents[3] / 'runtime',
                    *sources, '-o', lib], check=True)
    dll = ct.CDLL(str(lib))
    dll.vive_sws_image.argtypes = [POINTER, ct.c_size_t, POINTER, ct.c_size_t, *([WORD] * 6), ct.POINTER(WORD)]
    dll.vive_sws_image.restype = ct.c_bool
    dll.vive_sws_image_lanes.argtypes = [*dll.vive_sws_image.argtypes[:-1], WORD, ct.POINTER(WORD)]
    dll.vive_sws_image_lanes.restype = ct.c_bool
    dll.vive_sws_row_bytes.argtypes = [WORD, WORD, ct.POINTER(WORD)]
    dll.vive_sws_row_bytes.restype = ct.c_bool
    return dll


def stock(ffmpeg, src, from_fmt, to_fmt, width, height, *, scalar=False):
    dispatch = ('-cpuflags', '0') if scalar else ()
    return subprocess.check_output([
        ffmpeg, *dispatch, '-v', 'error', '-nostdin', '-filter_threads', '1', '-f', 'rawvideo',
        '-pixel_format', FORMATS[from_fmt], '-video_size', f'{width}x{height}', '-i', 'pipe:0',
        '-frames:v', '1', '-pix_fmt', FORMATS[to_fmt], '-threads:v', '1', '-f', 'rawvideo', 'pipe:1',
    ], input=src)


def pixels(fmt, w, h, full):
    rng = random.Random(41 + w * 19 + h * 31 + fmt)
    if fmt < 2:
        return rng.randbytes(row_bytes(fmt, w) * h)
    channels = (1, 1, 3, 3, 4, 2, 2)[fmt - 2]
    wide = fmt in (3, 5, 8)
    out = bytearray()
    for i in range(w * h):
        for c in range(channels):
            if full and wide:
                # Each channel traverses all 65536 codes, with a different permutation.
                v = (i * (1, 1223, 6829)[c] + c * 29) & 65535
            elif full:
                v = rng.randrange(256)
            elif i < len(EXTREMES):
                v = EXTREMES[(i + 7 * c) % len(EXTREMES)]
            else:
                v = rng.randrange(65536)
            out.extend(v.to_bytes(2, 'big') if wide else bytes((v & 255,)))
    return bytes(out)


def guarded(dll, src, ref, f, t, width, height, padded, *, lanes=None):
    sb, db = row_bytes(f, width), row_bytes(t, width)
    ss, ds = (sb + 7, db + 13) if padded else (sb, db)
    ns, nd = ss * (height - 1) + sb, ds * (height - 1) + db
    source = (BYTE * (ns + 16))(*([CANARY] * (ns + 16)))
    dest = (BYTE * (nd + 18))(*([CANARY] * (nd + 18)))
    expected = bytearray(dest)
    for y in range(height):
        source[3 + ss*y:3 + ss*y + sb] = src[sb*y:sb*(y + 1)]
    before = bytes(source)
    result = WORD(0xabcdef)
    args = [ct.cast(ct.byref(source, 3), POINTER), ns, ct.cast(ct.byref(dest, 5), POINTER), nd,
            f, t, width, height, ss, ds]
    if lanes is None:
        ok = dll.vive_sws_image(*args, ct.byref(result))
    else:
        ok = dll.vive_sws_image_lanes(*args, lanes, ct.byref(result))
    actual = bytes(dest)
    packed = bytearray()
    for y in range(height):
        start = 5 + ds*y
        packed.extend(actual[start:start+db])
        expected[start:start+db] = actual[start:start+db] if ref is None else ref[y*db:(y+1)*db]
    if not ok or result.value != nd or before != bytes(source) or actual != expected:
        off = next((i for i, (a, b) in enumerate(zip(actual, expected)) if a != b), None)
        raise AssertionError((FORMATS[f], FORMATS[t], width, height, padded, ok, result.value, nd,
                              off, None if off is None else (actual[off], expected[off])))
    return bytes(packed)


def reject(dll):
    src = (BYTE * 64)(*range(64))
    dst = (BYTE * 64)(*([CANARY] * 64))
    cases = {
        'unknown_format': (64, 64, 9, 6, 2, 2, 8, 8), 'no_rgba_endpoint': (64, 64, 2, 4, 2, 2, 8, 8),
        'zero_width': (64, 64, 6, 2, 0, 2, 8, 8), 'zero_height': (64, 64, 6, 2, 2, 0, 8, 8),
        'wide_dimension': (64, 64, 6, 2, 0x80000000, 1, 8, 8),
        'input_stride': (64, 64, 6, 2, 2, 2, 7, 2), 'output_stride': (64, 64, 2, 6, 2, 2, 2, 7),
        'short_last_source': (15, 64, 6, 2, 2, 2, 8, 8), 'short_last_destination': (64, 15, 2, 6, 2, 2, 8, 8),
        'overflowing_stride': (64, 64, 6, 2, 2, 2, 2**64-1, 8),
    }
    for name, args in cases.items():
        ns, nd, *words = args
        result = WORD(73)
        ok = dll.vive_sws_image(src, ns, dst, nd, *words, ct.byref(result))
        assert not ok and result.value == 73 and list(dst) == [CANARY]*64, name
    result = WORD(73)
    assert not dll.vive_sws_image(src, 16, src, 16, 6, 6, 2, 2, 8, 8, ct.byref(result))
    assert result.value == 73 and bytes(src) == bytes(range(64))
    assert not dll.vive_sws_image_lanes(src, 16, dst, 16, 6, 0, 2, 2, 8, 1, 2, ct.byref(result))
    assert result.value == 73 and list(dst) == [CANARY]*64
    return [*cases, 'overlapping_views', 'unknown_horizontal_lanes']


def qualify(args):
    version = subprocess.check_output([args.stock, '-version'], text=True).splitlines()[0]
    assert version.startswith('ffmpeg version 8.1.1 '), version
    with TemporaryDirectory(prefix='vive-sws-') as temp:
        dll = load_kernel(args.native_c.resolve(), args.cc, Path(temp))
        rows = []
        scalar_padding_frames = 0
        default_matched_frames = 0
        default_differing_bytes = 0
        first_difference = None
        for f, t in [*((i, 6) for i in range(len(FORMATS))), *((6, i) for i in range(len(FORMATS)) if i != 6)]:
            total, supplied = 0, 0
            for w, h in [*ORDINARY, (256, 256)]:
                for fmt in (f, t):
                    n = WORD()
                    assert dll.vive_sws_row_bytes(fmt, w, ct.byref(n)) and n.value == row_bytes(fmt, w)
                src = pixels(f, w, h, (w, h) == (256, 256))
                default = stock(args.stock, src, f, t, w, h)
                stride = row_bytes(t, w)
                assert len(default) == stride * h
                tight = guarded(dll, src, None, f, t, w, h, False)
                guarded(dll, src, tight, f, t, w, h, True)
                if t < 2 and w % 8:
                    scalar = stock(args.stock, src, f, t, w, h, scalar=True)
                    for padded in (False, True):
                        guarded(dll, src, scalar, f, t, w, h, padded, lanes=1)
                    scalar_padding_frames += 1
                if tight == default:
                    default_matched_frames += 1
                else:
                    for offset, (native, ffmpeg) in enumerate(zip(tight, default)):
                        if native != ffmpeg:
                            default_differing_bytes += 1
                            if first_difference is None:
                                first_difference = dict(source=FORMATS[f], destination=FORMATS[t], width=w,
                                                        height=h, offset=offset, native=native, ffmpeg=ffmpeg)
                total += w * h
                supplied += len(default)
            rows.append(dict(source=FORMATS[f], destination=FORMATS[t], images=len(ORDINARY)+1,
                             pixels=total, output_bytes=supplied, strides=['tight','padded']))
        refused = reject(dll)
    frames = sum(row['images'] for row in rows)
    return {'stock':version,'compiler_archive':args.native_c.resolve().parents[4].name,
            'input_sizes':[list(size) for size in [*ORDINARY, (256, 256)]],
            'profile':'one untagged rawvideo frame, native width/height, stock default color rules, single filter thread',
            'oracle_frames':frames,'native_conversions':2*frames,
            'default_dispatch':{'matched_frames':default_matched_frames,'differing_frames':frames-default_matched_frames,
                                'differing_bytes':default_differing_bytes,'first_difference':first_difference},
            'scalar_dispatch':{'partial_frames':scalar_padding_frames,'matched_conversions':2*scalar_padding_frames},
            'independent_oracle_pixels':sum(row['pixels'] for row in rows),
            'independent_oracle_bytes':sum(row['output_bytes'] for row in rows),
            'guarded_refusals':refused,'rows':rows}


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--native-c', type=Path, default=CACHE/'png-samples-fc5d5d53/core/.lake/build/bin/nativeC')
    p.add_argument('--stock', type=Path, default=CACHE/'vive-media-img2dec-close-builtin/stock/ffmpeg')
    p.add_argument('--cc', default=os.getenv('CC', 'cc'))
    p.add_argument('--report', type=Path)
    args = p.parse_args()
    record = qualify(args)
    if args.report:
        args.report.write_text(json.dumps(record, indent=2) + '\n')
    raw = record['default_dispatch']
    print(f"Default FFmpeg output matched {raw['matched_frames']}/{record['oracle_frames']} frames byte for byte. "
          f"{raw['differing_bytes']} bytes differed across {raw['differing_frames']} frames.")
    print(f"{record['scalar_dispatch']['matched_conversions']} conversions matched the scalar raw frames.")
    if raw['differing_frames']:
        raise SystemExit(1)
