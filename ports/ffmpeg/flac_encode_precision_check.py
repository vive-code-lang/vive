"""Cross-decode wide, tightly packed Vive FLAC frames and test exact-size publication."""
import argparse
import ctypes as C
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fixtures import verify_reference
from flac_check import BYTES, WORD, SENTINEL, command, frame, header, library, stream_for
from flac_precision_check import raw_name, sample_bytes
from flac_encode_frames_check import replay_reference
from reference import ROOT, REVISION


def encoder(native, tmp, entry):
    source = tmp/(entry+'.c')
    source.write_bytes(command([native, 'export', ROOT/'ports/ffmpeg/flac_encode.vive',
                               entry, 'vive_'+entry]))
    shared = tmp/(entry+'.so')
    command([os.environ.get('CC','cc'), '-std=c11', '-O2', '-fPIC', '-shared', '-I', ROOT/'core/runtime',
             source, '-o', shared])
    f = getattr(C.CDLL(str(shared)), 'vive_'+entry)
    f.argtypes = [*BYTES, *BYTES, *([WORD]*(6 if entry.endswith('_mode') else 5)), C.POINTER(WORD), C.POINTER(WORD)]
    f.restype = C.c_bool
    return f


def encode(f, pcm, channels, depth, count, capacity, number=0, mode=None):
    src = C.create_string_buffer(pcm)
    dst = (C.c_ubyte * (capacity+2))(*([0xa5]*(capacity+2)))
    used, written = WORD(SENTINEL), WORD(SENTINEL)
    extra = [] if mode is None else [mode]
    ok = f(src, len(pcm), C.byref(dst, 1), capacity, channels, 44100, depth, count, number,
           *extra, C.byref(used), C.byref(written))
    assert dst[0] == dst[-1] == 0xa5
    if not ok:
        assert bytes(dst) == b'\xa5'*(capacity+2) and used.value == written.value == SENTINEL
        return None
    assert used.value == count*channels*(depth//8) and 0 < written.value <= capacity
    assert bytes(dst)[written.value+1:] == b'\xa5'*(capacity+1-written.value)
    return bytes(dst)[1:written.value+1]


def signal(depth, chans, style, n):
    half = 1 << (depth - 1)
    rand = random.Random(9639 + 37*chans + depth)
    noise = [rand.randrange(-half, half) for _ in range(n)]
    if style == 'side':
        return [noise, [max(-half, min(half-1, x+i%3-1)) for i,x in enumerate(noise)]]
    if style == 'forbidden-residual':
        return [[half-1 if i != n//2 else -half for i in range(n)] for _ in range(chans)]
    if style == 'rice5':
        return [[rand.randrange(-(1<<18), 1<<18) for _ in range(n)] for _ in range(chans)]
    if style == 'noise':
        return [[rand.randrange(-half, half) for _ in range(n)] for _ in range(chans)]
    if style == 'ramp':
        return [[(min(i, n-1-i)*(ch+1)*half//(n*chans)) - half//2 for i in range(n)]
                for ch in range(chans)]
    return [[(-half if ch%2==0 else half-1)] * n for ch in range(chans)]


def run(ref, native, tmp, lake):
    verify_reference(ref)
    f, forced = (encoder(native, tmp, op) for op in ('flac_encode_frame_bits','flac_encode_frame_mode'))
    dec = library(native, os.environ.get('CC','cc'), tmp)
    lean_rows = []
    rice_methods = set()
    controls, assignments, kinds, refused = 0, set(), set(), 0
    results = []
    for depth in (8, 16, 24, 32):
        for chans in range(1, 9):
            for style in ('constant','ramp','noise',*(['side'] if chans==2 else []),
                          *(['rice5'] if depth > 16 and chans == 1 else []),
                          *(['forbidden-residual'] if depth==32 and chans==1 else [])):
                n = 257
                planes = signal(depth, chans, style, n)
                pcm = sample_bytes(planes, depth, depth//8)
                packet = encode(f, pcm, chans, depth, n, 2*len(pcm)+128)
                assert packet, (depth, chans, style)
                assert encode(f, pcm, chans, depth, n, len(packet)) == packet
                assert encode(f, pcm, chans, depth, n, len(packet)-1) is None
                assert encode(f, pcm[:-1], chans, depth, n, len(packet)) is None
                params = (chans,44100,depth,n)
                fields, start = header(dec, packet, params)
                kind = (packet[start] >> 1) & 63
                assert fields[0] == n
                if 8 <= kind <= 12:
                    index = (start+1)*8 + (kind-8)*depth
                    prefix = int.from_bytes(packet[index//8:index//8+2], 'big')
                    method = (prefix >> (14 - index%8)) & 3
                    rice_methods.add(method)
                if style == 'rice5':
                    assert 8 <= kind <= 12 and method == 1
                if style == 'constant':
                    assert kind == 0
                if style == 'forbidden-residual':
                    assert kind == 1
                if style == 'side':
                    assert fields[1] == 8, (depth, style, fields)
                got, _ = frame(dec, packet, params, n*chans*(2 if depth<=16 else 4))
                expected = sample_bytes(planes, depth, 2 if depth<=16 else 4)
                assert got == (len(packet), expected)
                stream = stream_for(packet,n,chans,bps=depth)
                actual = command([ref,'-v','error','-xerror','-f','flac','-i','pipe:0','-f',raw_name(depth),'pipe:1'],
                                 input=stream)
                assert actual == expected, (depth,chans,style)
                assignments.add(fields[1]); kinds.add(kind)
                results.append({'depth':depth,'channels':chans,'style':style,'assignment':fields[1],
                                'first_subframe':kind,'packet_bytes':len(packet)})
                controls += 1
                refused += 2
    for depth in (8,16,24,32):
        planes = signal(depth, 2, 'noise', 29)
        half = 1 << (depth-1)
        planes[0][:4], planes[1][:4] = [-half,half-1,-1,0], [half-1,-half,0,-1]
        src = sample_bytes(planes, depth, depth//8)
        want = sample_bytes(planes, depth, 2 if depth <= 16 else 4)
        for mode in (1,8,9,10):
            packet = encode(forced, src, 2, depth, 29, 400, mode=mode)
            assert packet and packet[3] >> 4 == mode
            native_result, _ = frame(dec, packet, (2,44100,depth,29), len(want))
            assert native_result == (len(packet), want)
            stream = stream_for(packet,29,2,bps=depth)
            assert command([ref,'-v','error','-xerror','-f','flac','-i','pipe:0','-f',raw_name(depth),'pipe:1'],
                           input=stream) == want
            assignments.add(mode)
            assert encode(forced, src, 2, depth, 29, len(packet), mode=mode) == packet
            assert encode(forced, src, 2, depth, 29, len(packet)-1, mode=mode) is None
            refused += 1
            if lake:
                cap = len(packet) + 5
                index = len(lean_rows)
                (tmp/f'{index}.pcm').write_bytes(src)
                (tmp/f'{index}.dst').write_bytes(packet+b'\xac'*(cap-len(packet)))
                lean_rows.append([index,2,44100,29,0,1,len(packet),depth,mode])
    for ch, mode in [(1,8),(3,9),(2,2),(2,11)]:
        assert encode(forced, b'\0'*(ch*2), ch,16,1,100,mode=mode) is None
        refused += 1
    if lake:
        for ch, depth, cap in [(8,32,72),(2,24,1)]:
            src = b'\0'*(ch*17*(depth//8))
            packet = encode(forced,src,ch,depth,17,cap,mode=0)
            size = len(packet or b'')
            index = len(lean_rows)
            (tmp/f'{index}.pcm').write_bytes(src)
            (tmp/f'{index}.dst').write_bytes((packet or b'')+b'\xac'*(cap-size))
            lean_rows.append([index,ch,44100,17,0,int(packet is not None),size,depth,0])
        replay_reference(tmp,lake,lean_rows)
    pcm = b'\0'*8
    for ch,depth,n,num in [(1,4,1,0),(1,12,1,0),(1,20,1,0),(0,16,1,0),(9,16,1,0),
                           (1,32,0,0),(1,32,65536,0),(1,32,1,1<<31)]:
        assert encode(f,pcm,ch,depth,n,64,num) is None
        refused += 1
    return {'reference_revision':REVISION,'positive_frames':controls+16,'forced_stereo_frames':16,'checked_refusals':refused,
            'rice_methods':sorted(rice_methods),'heap_free_lean_cases':len(lean_rows),
            'depths':[8,16,24,32],'channels':list(range(1,9)),'assignments':sorted(assignments),
            'first_subframe_types':sorted(kinds),'frames':results}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--reference',type=Path,required=True)
    ap.add_argument('--native-c',type=Path,default=ROOT/'core/.lake/build/bin/nativeC')
    ap.add_argument('--report',type=Path)
    ap.add_argument('--lake',type=Path,help='Replay explicit layouts and refused frames in the Lean interpreter.')
    args=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='vive-flac-encode-depth-') as d:
        report=run(args.reference.resolve(),args.native_c.resolve(),Path(d),args.lake.resolve() if args.lake else None)
    if args.report:
        args.report.write_text(json.dumps(report,indent=2)+'\n')
    print(f"{report['positive_frames']} FLAC frames matched original PCM in Vive and pinned FFmpeg; "
          f"{report['checked_refusals']} encoder refusals preserved all output")


if __name__=='__main__':
    main()
