"""Exercise the checked PNG scanlines and complete registered PNG/APNG decoder."""
import argparse
import ctypes as C
import json
import os
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile
import zlib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from reference import ROOT, RELEASE, REVISION

KINDS = ('None', 'Sub', 'Up', 'Average', 'Paeth')
BPPS = (1, 2, 3, 4, 6, 8)
ADAM7 = ((0,0,8,8), (4,0,8,8), (0,4,4,8), (2,0,4,4), (0,2,2,4), (1,0,2,2), (0,1,1,2))
CHANNELS = {0: 1, 2: 3, 3: 1, 4: 2, 6: 4}
SIGNATURE = b'\x89PNG\r\n\x1a\n'
SENTINEL = 0xc0017654f00dd00d


def run(*args, **kw):
    return subprocess.check_output([str(a) for a in args], **kw)


def predict(kind, left, up, corner):
    if kind == 0: return 0
    if kind == 1: return left
    if kind == 2: return up
    if kind == 3: return (left + up) // 2
    target = left + up - corner
    return min((left, up, corner), key=lambda candidate: abs(target - candidate))


def residual(raw, prior, kind, step):
    return bytes((v - predict(kind, raw[i-step] if i >= step else 0, prior[i],
                              prior[i-step] if i >= step else 0)) & 255 for i, v in enumerate(raw))


def library(native, cc, tmp):
    units = []
    for name in ('png_unfilter', 'png_unfilter_inplace'):
        c = tmp / (name + '.c')
        c.write_bytes(run(native, 'export', HERE / 'png.vive', name, 'vive_' + name))
        units.append(c)
    so = tmp / 'rows.so'
    run(cc, '-std=c11', '-O3', '-shared', '-fPIC', '-I', ROOT / 'core/runtime', *units, '-o', so)
    lib = C.CDLL(str(so))
    span = [C.c_void_p, C.c_size_t]
    for func, spans in [(lib.vive_png_unfilter, 3), (lib.vive_png_unfilter_inplace, 2)]:
        func.argtypes = [*(span * spans), C.c_uint64, C.c_uint64, C.POINTER(C.c_uint64)]
        func.restype = C.c_bool
    return lib


def direct(lib):
    rng = random.Random(239)
    calls, denied = 0, 0

    def invoke(data, previous, kind, bpp, inplace, cap=None, prev_n=None, alias=False):
        nonlocal calls
        cap = len(data) if cap is None else cap
        buf = C.create_string_buffer(bytes([0xa5]) + (previous if inplace else bytes([0xa5]) * cap) + b'\xa5')
        original = buf.raw
        dst = C.byref(buf, 1)
        src = dst if alias else C.create_string_buffer(data)
        out = C.c_uint64(SENTINEL)
        if inplace:
            ok = lib.vive_png_unfilter_inplace(src, len(data), dst, cap, kind, bpp, C.byref(out))
        else:
            prev = C.create_string_buffer(previous) if previous else None
            ok = lib.vive_png_unfilter(src, len(data), prev, len(previous) if prev_n is None else prev_n,
                                       dst, cap, kind, bpp, C.byref(out))
        calls += 1
        if not ok:
            assert buf.raw == original and out.value == SENTINEL
            return None
        assert out.value == len(data) and buf.raw[:1] == original[:1] and buf.raw[1+len(data):] == original[1+len(data):]
        return buf.raw[1:1+len(data)]

    for bpp in BPPS:
        for width in (1, 2, 11, 37, 257):
            n = width * bpp
            raw = bytes(rng.randrange(256) for _ in range(n))
            top = bytes(rng.randrange(256) for _ in range(n))
            for kind in range(5):
                enc = residual(raw, top, kind, bpp)
                assert invoke(enc, top, kind, bpp, False, cap=n+3) == raw
                assert invoke(enc, top, kind, bpp, True) == raw
                assert invoke(residual(raw, bytes(n), kind, bpp), b'', kind, bpp, False, cap=n+3) == raw
    # A tie with upper-left must prefer left, then up; wrapping occurs after selecting a predictor.
    for a, b, c in [(0,3,1), (3,0,1), (255,249,253), (249,255,253), (128,129,128), (0,255,128)]:
        top = bytes([c,b]); raw = bytes([a,(251 + predict(4,a,b,c)) & 255]); encoded = residual(raw,top,4,1)
        for inplace in (False, True):
            assert invoke(encoded, top, 4, 1, inplace) == raw
    for inplace in (False, True):
        bad = [(5,1,8,False), (255,1,8,False), (0,0,8,False), (0,5,8,False), (0,7,8,False),
               (0,9,8,False), (1,1,7,False), (1,1,8,True)]
        for kind,bpp,cap,alias in bad:
            assert invoke(bytes(8), bytes(8), kind, bpp, inplace, cap=cap, alias=alias) is None
            denied += 1
    assert invoke(bytes(8), bytes(7), 4, 2, False) is None
    denied += 1
    # The public row ABI also accepts partial pixels and longer prior loans.
    # Exercise both sides of eight-byte packed groups with independently built residuals.
    partial_calls = calls
    for bpp in BPPS:
        for n in [*range(bpp, bpp + 24), 63, 64, 65, 127, 128, 129, 2033, 2048, 2049, 4092]:
            raw = rng.randbytes(n)
            previous = rng.randbytes(n)
            for kind in range(5):
                encoded = residual(raw, previous, kind, bpp)
                assert invoke(encoded, previous, kind, bpp, False, cap=n+3) == raw
                assert invoke(encoded, previous+b'pad', kind, bpp, False, cap=n+3) == raw
                assert invoke(encoded, previous, kind, bpp, True) == raw
                first = residual(raw, bytes(n), kind, bpp)
                assert invoke(first, b'', kind, bpp, False, cap=n+3) == raw
    partial_calls = calls - partial_calls
    return {'calls': calls, 'partial_width_and_longer_view_calls': partial_calls,
            'refusals_with_untouched_destination_and_count': denied,
            'filter_types': list(KINDS), 'bytes_per_pixel': list(BPPS),
            'cases': ['previous row distinct', 'previous row in place', 'empty previous on first row',
                      'Paeth ties and byte wrap', 'short spans, illegal filter/BPP and overlapping source refused']}


def chunk(kind, data):
    return struct.pack('>I', len(data)) + kind + data + struct.pack('>I', zlib.crc32(kind + data))


def packed(samples, depth):
    if depth == 8: return bytes(samples)
    if depth == 16: return struct.pack(f'>{len(samples)}H', *samples)
    bits = ''.join(f'{x:0{depth}b}' for x in samples)
    bits += '0' * (-len(bits) % 8)
    return int(bits or '0', 2).to_bytes(len(bits) // 8, 'big')


def planes(w, h, color, depth, seed):
    mask = (1 << depth) - 1
    return [[tuple(((x * 79 + y * 43 + x*y*13 + k*67 + seed*31) * (257 if depth == 16 else 1) + (x ^ y) * k) & mask
                   for k in range(CHANNELS[color])) for x in range(w)] for y in range(h)]


def scanlines(pixels, color, depth, interlaced, first_kind):
    h, w = len(pixels), len(pixels[0])
    step = (CHANNELS[color] * depth + 7) // 8
    blob, kinds = bytearray(), []
    for p, (x0,y0,dx,dy) in enumerate(ADAM7 if interlaced else [(0,0,1,1)]):
        if x0 >= w or y0 >= h: continue
        prior = None
        for row_index,y in enumerate(range(y0,h,dy)):
            row = packed([v for x in range(x0,w,dx) for v in pixels[y][x]], depth)
            if prior is None: prior = bytes(len(row))
            kind = (first_kind + p + row_index) % 5
            blob.append(kind); blob += residual(row, prior, kind, step)
            kinds.append(kind); prior = row
    return bytes(blob), kinds


def png(w, h, color, depth, interlace, first_kind, seed=0):
    pixels = planes(w,h,color,depth,seed)
    raw, kinds = scanlines(pixels,color,depth,interlace,first_kind)
    initial = SIGNATURE + chunk(b'IHDR', struct.pack('>IIBBBBB', w,h,depth,color,0,0,interlace))
    if color == 3:
        plte = [bytes([(i*37+11)&255,(i*63+19)&255,(i*79+23)&255]) for i in range(1<<depth)]
        initial += chunk(b'PLTE', b''.join(plte))
        fmt, expected = 'rgb24', b''.join(plte[p[0]] for row in pixels for p in row)
    elif color == 0 and depth < 8:
        fmt = 'gray'; expected = bytes(p[0] * 255 // ((1<<depth)-1) for row in pixels for p in row)
    else:
        fmt = {0: ('gray','gray16be'), 2: ('rgb24','rgb48be'), 4: ('ya8','ya16be'),
               6: ('rgba','rgba64be')}[color][depth == 16]
        expected = b''.join(packed([v for p in row for v in p],depth) for row in pixels)
    compressed = zlib.compress(raw)
    stream = initial + chunk(b'IDAT',compressed[:5]) + chunk(b'IDAT',compressed[5:]) + chunk(b'IEND',b'')
    return stream, fmt, expected, kinds


def apng(w, h, offset=False, interlace=False):
    out = SIGNATURE + chunk(b'IHDR',struct.pack('>IIBBBBB',w,h,8,6,0,0,interlace)) + chunk(b'acTL',struct.pack('>II',2,1))
    expected, canvas, sequence, rows = bytearray(), bytearray(w*h*4), 0, 0
    for index in range(2):
        x, y = (2, 1) if index and offset else (0, 0)
        fw, fh = (w-4, h-3) if index and offset else (w, h)
        pixels = planes(fw,fh,6,8,index+9)
        out += chunk(b'fcTL',struct.pack('>IIIIIHHBB',sequence,fw,fh,x,y,1,10,0,0))
        sequence += 1
        scan, filters = scanlines(pixels,6,8,interlace,index+3)
        rows += len(filters)
        if index == 0:
            out += chunk(b'IDAT',zlib.compress(scan))
        else:
            out += chunk(b'fdAT',struct.pack('>I',sequence)+zlib.compress(scan))
            sequence += 1
        for j, row in enumerate(pixels):
            at = ((y+j)*w+x)*4
            canvas[at:at+fw*4] = bytes(v for px in row for v in px)
        expected += canvas
    return out + chunk(b'IEND',b''), bytes(expected), rows


def transparency(w, h, color, interlace):
    depth = 4 if color == 3 else 8
    data, _, _, kinds = png(w,h,color,depth,interlace,2)
    pixels = planes(w,h,color,depth,0)
    if color == 3:
        alphas = [(19*i)&255 for i in range(1<<depth)]
        trns = bytes(alphas)
        want = bytes(c for row in pixels for (i,) in row for c in
                     ((i*37+11)&255,(i*63+19)&255,(i*79+23)&255,alphas[i]))
    else:
        key = pixels[0][0]
        trns = struct.pack('>HHH', *key)
        want = bytes(c for row in pixels for px in row for c in (*px, 0 if px==key else 255))
    at = 8
    while data[at+4:at+8] != b'IDAT':
        at += int.from_bytes(data[at:at+4], 'big') + 12
    return data[:at] + chunk(b'tRNS',trns) + data[at:], want, kinds


def decode(exe, file, fmt, animation=False, env=None, probe_stream=True):
    args = [exe, '-v','error','-xerror', '-f','apng' if animation else 'image2', '-c:v','apng' if animation else 'png',
            *([] if probe_stream else ['-nofind_stream_info']), '-i', file, '-map','0:v:0','-fps_mode','passthrough','-f','rawvideo','-pix_fmt',fmt,'pipe:1']
    return subprocess.run(list(map(str,args)), capture_output=True, env=env)


def images(stock, vive, directory):
    results = []
    specs = [(0,n) for n in (1,2,4,8,16)] + [(3,n) for n in (1,2,4,8)] + [(c,n) for c in (2,4,6) for n in (8,16)]
    for interlace in (0,1):
        for j,(color,depth) in enumerate(specs):
            w,h = 27,19
            stream,fmt,expected,kinds = png(w,h,color,depth,interlace,j%5)
            label=f'c{color}-d{depth}-adam{interlace}'
            file = directory / (label+'.png'); file.write_bytes(stream)
            for exe in (stock,vive):
                r = decode(exe,file,fmt)
                assert r.returncode == 0 and r.stdout == expected, (exe,label,fmt,r.stderr,len(r.stdout),len(expected),next((i for i,(a,b) in enumerate(zip(r.stdout,expected)) if a!=b),None))
            results.append({'case':label,'width':w,'height':h,'pix_fmt':fmt,'bpp':(CHANNELS[color]*depth+7)//8,
                            'scanlines':len(kinds),'filters':sorted(set(kinds)),'pixel_bytes':len(expected)})
    # Small Adam7 images skip entire passes; each nonempty first row must use zero top pixels.
    for w,h in ((1,1),(1,9),(8,1),(3,2)):
        data,fmt,expected,kinds = png(w,h,6,16,1,4)
        label=f'tiny-{w}x{h}';file=directory/(label+'.png');file.write_bytes(data)
        for exe in (stock,vive):
            r=decode(exe,file,fmt);assert r.returncode==0 and r.stdout==expected,(label,exe,r.stderr)
        results.append({'case':label,'scanlines':len(kinds),'filters':sorted(set(kinds)),'pixel_bytes':len(expected)})
    for interlace in (False, True):
        for color in (2,3):
            stream,expected,kinds=transparency(19,17,color,interlace)
            label=f'trns-c{color}-adam{int(interlace)}'; file=directory/(label+'.png'); file.write_bytes(stream)
            for exe in (stock,vive):
                r=decode(exe,file,'rgba');assert r.returncode==0 and r.stdout==expected,(exe,label,r.stderr)
            results.append({'case':label,'scanlines':len(kinds),'filters':sorted(set(kinds)),'pixel_bytes':len(expected)})
    for offset,interlace in ((False,False),(True,False),(True,True)):
        stream,expected,rows=apng(17,9,offset,interlace); label=f'apng-offset{int(offset)}-adam{int(interlace)}'
        file=directory/(label+'.apng');file.write_bytes(stream)
        for exe in (stock,vive):
            r=decode(exe,file,'rgba',True);assert r.returncode==0 and r.stdout==expected,(label,exe,r.stderr,len(r.stdout),len(expected))
        results.append({'case':label,'decoded_frames':2,'scanlines':rows,'pixel_bytes':len(expected)})
    return results


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--native-c',type=Path,default=ROOT/'core/.lake/build/bin/nativeC')
    p.add_argument('--stock',type=Path);p.add_argument('--vive',type=Path);p.add_argument('--report',type=Path)
    args=p.parse_args()
    if bool(args.stock) != bool(args.vive): p.error('specify both --stock and --vive')
    with tempfile.TemporaryDirectory(prefix='vive-png-') as d:
        temp=Path(d);report={'ffmpeg_release':RELEASE,'ffmpeg_revision':REVISION,
                             'direct':direct(library(args.native_c.resolve(),os.environ.get('CC','cc'),temp))}
        if args.stock:
            report['images']=images(args.stock.resolve(),args.vive.resolve(),temp)
    if args.report: args.report.write_text(json.dumps(report,indent=2)+'\n')
    print('Vive rows matched the independent forward-filter oracle;',len(report.get('images',[])),'complete PNG/APNG fixtures matched.')


if __name__=='__main__': main()
