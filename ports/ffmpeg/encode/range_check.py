"""Compare the two Vive byte maps to the pinned libswscale YUV420P conversion."""
import argparse
import ctypes as C
import json
import os
from pathlib import Path
import platform
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from reference import RELEASE, REVISION
COMPILER = '4f0088599786dac617866c53603416c915ac46da'
CORE = ROOT/'.research-cache/ffmpeg/releases'/COMPILER/'core'
DEFAULT_STOCK = ROOT/'.research-cache/ffmpeg/vive-media-reverse-builtin/stock'
YUV420P = ((1,1), (2,2), (2,3), (3,2), (7,9), (15,17), (16,16), (17,19), (31,23),
           (32,32), (33,31), (47,31), (48,32), (63,7), (64,8), (65,17), (129,33), (257,33))
LARGE = ((320,181), (352,288), (641,359), (1920,1080))
STEPS = tuple(bytes((code+i) & 255 for code in range(256)) for i in range(256))
SENTINEL = 0xfaced001cafe0123


def libraries(build, compiler, runtime, cc, work):
    cfg = dict(line.split('=',1) for line in (build/'ffbuild/config.mak').read_text().splitlines()
               if '=' in line)
    libs = ('swscale','avutil')
    deps = [arg for name in libs for arg in shlex.split(cfg['EXTRALIBS-'+name])]
    oracle = work/'sws.so'
    subprocess.run([*shlex.split(cfg['CC']), '-shared','-fPIC','-std=c11','-O2','-I',build,
                    '-I',(build/'src').resolve(),HERE/'range_oracle.c',
                    *(build/f'lib{name}/lib{name}.a' for name in libs),*deps,'-o',oracle],check=True)
    generated = []
    for name in ('range_luma','range_chroma'):
        path = work/(name+'.c')
        with path.open('w') as f:
            subprocess.run([compiler,'export',HERE/'range.vive',name,'vive_'+name],stdout=f,check=True)
        generated.append(path)
    maps = work/'maps.so'
    subprocess.run([cc,'-shared','-fPIC','-std=c11','-O3','-I',runtime,*generated,'-o',maps],check=True)
    sws, vive = C.CDLL(str(oracle)), C.CDLL(str(maps))
    sws.range_probe_cpu.argtypes = [C.c_int]
    sws.range_probe_open.argtypes = [C.c_int]*5
    sws.range_probe_open.restype = C.c_void_p
    sws.range_probe_frame.argtypes = [C.c_void_p,C.c_void_p,C.c_void_p,C.c_int]
    sws.range_probe_close.argtypes = [C.c_void_p]
    sws.range_probe_close.restype = None
    for fn in (vive.vive_range_luma, vive.vive_range_chroma):
        fn.argtypes = [C.c_void_p,C.c_size_t,C.POINTER(C.c_uint64)]
        fn.restype = C.c_bool
    return sws, vive


def geometry(w,h):
    return ((w,h), ((w+1)//2,(h+1)//2), ((w+1)//2,(h+1)//2))


def pattern(w,h,flat):
    result = bytearray()
    for plane,(pw,ph) in enumerate(geometry(w,h)):
        for y in range(ph):
            for x in range(pw):
                value = plane*79 if flat else (x*17+y*37+plane*53) ^ (x*y*13+31*(x//3)) ^ (y//2)
                result.append(value & 255)
    return bytes(result)


def checked(vive, raw, ylen):
    # The encoder owns tight, writable Y4M packet bytes, so U and V share
    # one contiguous chroma call. Keep canaries on both sides of the packet.
    storage = C.create_string_buffer(b'\x9e'+raw+b'\x6a')
    for fn,off,n in ((vive.vive_range_luma,0,ylen),
                     (vive.vive_range_chroma,ylen,len(raw)-ylen)):
        count = C.c_uint64(SENTINEL)
        assert fn(C.byref(storage,off+1),n,C.byref(count)) and count.value==n
    assert storage.raw[0] == 0x9e and storage.raw[len(raw)+1] == 0x6a
    return storage.raw[1:1+len(raw)]


def boundary(vive):
    denied = accepted = 0
    for fn in (vive.vive_range_luma,vive.vive_range_chroma):
        for n in (0,1,7,15,16,31,32,63,64,65,256,257):
            data = C.create_string_buffer(bytes(range(256))+b'\xff')
            before = data.raw
            out = C.c_uint64(SENTINEL)
            assert fn(data,n,C.byref(out)) and out.value == n and data.raw[n:]==before[n:]
            accepted += 1
        data = C.create_string_buffer(bytes(range(32)))
        before = data.raw
        out = C.c_uint64(SENTINEL)
        assert not fn(None,1,C.byref(out)) and out.value==SENTINEL
        assert not fn(data,16,None) and data.raw==before
        assert not fn(data,16,C.cast(C.byref(data,8),C.POINTER(C.c_uint64))) and data.raw==before
        assert fn(None,0,C.byref(out)) and out.value==0
        accepted += 1
        denied += 3
    return dict(accepted=accepted,refusals_with_unchanged_output=denied)


def sweep(sws,vive,w,h,seeds,align=1,start=0,bt709=0,flat=False):
    base = pattern(w,h,flat)
    result = C.create_string_buffer(len(base))
    context = sws.range_probe_open(w,h,align,start,bt709)
    assert context, (w,h,align,start)
    try:
        for code in seeds:
            raw = base.translate(STEPS[code])
            rc = sws.range_probe_frame(context,raw,result,code^0xa5)
            assert rc == 0, (w,h,align,start,bt709,code,rc)
            expected = result.raw[:len(raw)]
            actual = checked(vive,raw,w*h)
            if actual != expected:
                i = next(i for i,(x,y) in enumerate(zip(actual,expected)) if x!=y)
                raise AssertionError((w,h,align,start,bt709,flat,code,i,raw[i],actual[i],expected[i]))
    finally:
        sws.range_probe_close(context)
    return dict(width=w,height=h,align=align,source_offset=start,metadata='bt709' if bt709 else 'unspecified',
                texture='flat' if flat else 'mixed-neighbor',frames=len(seeds),bytes=len(base)*len(seeds),
                all_codes_at_each_plane_coordinate=len(seeds)==256)


def code_tables(sws,vive):
    w, h = 512, 8
    raw = b''.join((bytes(range(256))*(pw*ph//256)) for pw,ph in geometry(w,h))
    out = C.create_string_buffer(len(raw))
    ctx = sws.range_probe_open(w,h,1,0,0)
    assert ctx
    try:
        assert sws.range_probe_frame(ctx,raw,out,0xa5)==0
    finally:
        sws.range_probe_close(ctx)
    expected = out.raw[:len(raw)]
    assert checked(vive,raw,w*h)==expected
    ysize, csize = w*h,w*h//4
    tables = [expected[i:i+256] for i in (0,ysize,ysize+csize)]
    assert tables[1]==tables[2]
    # Check which nominal rational rounding choices differ from the actual scaler.
    deviations = {}
    for name,scale,actual in [('luma',219,tables[0]),('chroma',224,tables[1])]:
        deviations[name] = [[x,16+(x*scale+127)//255,value] for x,value in enumerate(actual)
                            if value != 16+(x*scale+127)//255]
    return dict(luma_hex=tables[0].hex(),chroma_hex=tables[1].hex(),
                compared_to_nominal_rational=deviations)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stock-build',type=Path,default=DEFAULT_STOCK)
    p.add_argument('--native-c',type=Path,default=CORE/'.lake/build/bin/nativeC')
    p.add_argument('--compiler-revision',help='Revision of an explicitly supplied nativeC executable')
    p.add_argument('--runtime',type=Path,default=CORE/'runtime')
    p.add_argument('--cc',default=os.environ.get('CC','cc'))
    p.add_argument('--report',type=Path)
    a = p.parse_args()
    with tempfile.TemporaryDirectory(prefix='vive-pixel-range-') as dirname:
        build = a.stock_build.resolve()
        assert (build/'src/RELEASE').read_text().strip() == RELEASE
        sws,vive = libraries(build,a.native_c.resolve(),a.runtime.resolve(),a.cc,Path(dirname))
        runs = {}
        for scalar in (False,True):
            cpu = sws.range_probe_cpu(scalar)
            results = [sweep(sws,vive,w,h,range(256)) for w,h in YUV420P]
            results += [sweep(sws,vive,47,31,range(256),flat=True),
                        sweep(sws,vive,33,31,range(256),align=32,start=1,bt709=1),
                        sweep(sws,vive,65,17,range(256),align=64,start=3)]
            results += [sweep(sws,vive,w,h,(0,37,127,218,255)) for w,h in LARGE]
            runs['scalar' if scalar else 'native'] = dict(cpu_flags=cpu,profiles=results,
                frames=sum(x['frames'] for x in results),bytes=sum(x['bytes'] for x in results),
                code_tables=code_tables(sws,vive))
        assert runs['native']['code_tables'] == runs['scalar']['code_tables']
        check = boundary(vive)
    revision = a.compiler_revision
    if revision is None and a.native_c.resolve() == (CORE/'.lake/build/bin/nativeC').resolve():
        revision = COMPILER
    report = dict(ffmpeg_release=RELEASE,ffmpeg_revision=REVISION,core_release=revision,
                  conversion='YUV420P 8-bit progressive JPEG to MPEG, same geometry, default bicubic, unspecified chroma location',
                  platform=platform.platform(),
                  cc=subprocess.check_output([a.cc,'--version'],text=True).splitlines()[0],runs=runs,
                  direct_boundary=check)
    if a.report:
        a.report.parent.mkdir(parents=True,exist_ok=True)
        a.report.write_text(json.dumps(report,indent=2)+'\n')
    print(f"Matched stock on {sum(s['frames'] for s in runs.values())} frames, "
          f"{sum(s['bytes'] for s in runs.values()):,} active sample bytes; boundary {check}.")


if __name__ == '__main__':
    main()
