"""Check stock and opt-in FFmpeg PNG scanlines, FATE, registered callbacks and clean failures."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from png_build import ENTRIES, OUT, REPO, SAN
from qoi_upstream_check import link_line
sys.path.insert(0, str(HERE.parent))
from png_check import BPPS, KINDS, SIGNATURE, chunk, decode, direct, images, library, planes, run, scanlines
from reference import RELEASE, REVISION
import struct
import zlib

FATE = ('fate-lavf-png', 'fate-lavf-gray16be.png', 'fate-lavf-rgb48be.png')


def config(build):
    return (build / 'ffbuild/config.mak').read_text().splitlines()


def verify_build(build, checked, sanitizer=False):
    banner = run(build / 'ffmpeg', '-version').decode().splitlines()[0]
    assert banner.startswith(f'ffmpeg version {RELEASE} '), banner
    names = {line.split()[-1].lstrip('_') for line in run('nm','-u',build/'libavcodec/pngdec.o').decode().splitlines() if line.split()}
    wanted = {'vive_' + s for s in ENTRIES}
    assert names & wanted == (wanted if checked else set()), names & wanted
    lines = config(build)
    assert 'CONFIG_ZLIB=yes' in lines
    link = next(x.removeprefix('EXTRALIBS-avcodec=') for x in lines if x.startswith('EXTRALIBS-avcodec='))
    assert '-lz' in link.split() and ('-lvive_png' in link.split()) == checked, link
    if sanitizer:
        assert '-fsanitize=address,undefined' in next(s for s in lines if s.startswith('CFLAGS='))
    run('make', '-j4', *FATE, 'KEEP_FILES=1', cwd=build)
    receipts = {}
    for target in FATE:
        name = target.removeprefix('fate-')
        receipt = (build / 'tests/data/fate' / (name + '.rep')).read_text().strip()
        assert receipt.startswith(name+':0:'), receipt
        receipts[target] = receipt
    return {'codec_imports': sorted(names & wanted), 'libavcodec_libraries': link.split(),
            'upstream_zlib': True, 'fate': receipts}


def cross_fate(stock, checked):
    output = []
    for target in FATE:
        collection = target.removeprefix('fate-lavf-')
        root = Path('tests/data/images') / collection
        files = sorted((stock / root).glob('*.png'))
        assert len(files) == 13, (collection,len(files))
        row_bytes = compressed = 0
        for source in files:
            other = checked / root / source.name
            a, b = source.read_bytes(), other.read_bytes()
            assert a == b  # Both encoders are unmodified FFmpeg.
            w,h = struct.unpack_from('>II',a,16)
            control = decode(stock/'ffmpeg',source,'rgba64be')
            forward = decode(checked/'ffmpeg',source,'rgba64be')
            reverse = decode(stock/'ffmpeg',other,'rgba64be')
            assert control.returncode == forward.returncode == reverse.returncode == 0
            assert len(control.stdout) == w*h*8 and control.stdout == forward.stdout == reverse.stdout
            row_bytes += len(control.stdout); compressed += len(a)
        output.append({'target':target, 'frames':len(files), 'cross_decoded_rgba64_bytes':row_bytes,
                       'matching_encoded_bytes':compressed})
    return output


def traced_exe(build, temp, sanitized):
    link = link_line(build)
    cc = link[0]
    flags = SAN if sanitized else []
    units = []
    for name, renamed in zip(ENTRIES, ('png_real_row','png_real_inplace')):
        obj = temp / (name + '.o')
        run(cc, '-O2', '-std=c11', *flags, '-I', REPO/'core/runtime', f'-Dvive_{name}={renamed}',
            '-c', build.parent/'link'/(name+'.c'), '-o', obj)
        units.append(obj)
    obj = temp/'probe.o'
    run(cc, '-O2', '-std=c11', *flags, '-I', HERE, '-c', HERE/'png_probe.c', '-o', obj)
    units.append(obj)
    exe = temp/'ffmpeg-traced'
    link[link.index('ffmpeg_g')] = str(exe)
    at = link.index('-lvive_png')
    link[at:at+1] = list(map(str,units))
    run(*link,cwd=build)
    return exe


def check_trace(exe, directory, fixtures):
    counts, first, bpps = Counter(), Counter(), {'row':set(), 'adam7':set()}
    for case in fixtures:
        name = case['case']
        animation = name.startswith('apng-')
        file = directory / (name + ('.apng' if animation else '.png'))
        fmt = case.get('pix_fmt', 'rgba' if animation or 'trns-' in name else 'rgba64be')
        result = decode(exe,file,fmt,animation,env={**os.environ,'VIVE_PNG_TRACE':'1'},probe_stream=False)
        assert result.returncode == 0 and len(result.stdout) == case['pixel_bytes'], (name,result.stderr)
        rows = [line.split() for line in result.stderr.decode().splitlines() if line.startswith('VIVE-PNG-ROW ')]
        assert len(rows) == case['scanlines'], (name, len(rows), case['scanlines'])
        for _,path,kind,bpp,n,up in rows:
            counts[path,int(kind)] += 1
            bpps[path].add(int(bpp))
            if int(up) == 0: first[int(kind)] += 1
    assert all(counts[path,i] for path in bpps for i in range(5)), counts
    assert all(first[i] for i in range(5)), first
    assert all(values == set(BPPS) for values in bpps.values()), bpps
    return {'calls_by_route_and_filter':{path:{KINDS[i]:counts[path,i] for i in range(5)} for path in bpps},
            'bytes_per_pixel_by_route':{p:sorted(v) for p,v in bpps.items()},
            'ordinary_first_rows_by_filter':{KINDS[i]:first[i] for i in range(5)}}


def negatives(stock, checked, probe, temp):
    failures = []
    for path, normal in [('row','c6-d8-adam0.png'),('adam7','c6-d8-adam1.png')]:
        for action in ('refuse','short'):
            mode = path+'-'+action
            got = decode(probe,temp/normal,'rgba',env={**os.environ,'VIVE_PNG_PROBE':mode})
            assert got.returncode and not got.stdout and f'VIVE-PNG-PROBE {mode}'.encode() in got.stderr, (mode,got.stderr)
            failures.append(mode)
    malformed = []
    for interlace in (0,1):
        w,h=9,5
        scan, _ = scanlines(planes(w,h,6,8,0),6,8,interlace,0)
        bad = bytes([5])+scan[1:]
        data = (SIGNATURE+chunk(b'IHDR',struct.pack('>IIBBBBB',w,h,8,6,0,0,interlace))+
                chunk(b'IDAT',zlib.compress(bad))+chunk(b'IEND',b''))
        file=temp/f'bad-filter-adam{interlace}.png';file.write_bytes(data)
        ctrl=decode(stock,file,'rgba');got=decode(checked,file,'rgba')
        assert got.returncode and not got.stdout, (interlace,got.stderr)
        malformed.append({'adam7':bool(interlace),'checked_exit':got.returncode,'checked_output_bytes':len(got.stdout),
                          'stock_exit':ctrl.returncode,'stock_output_bytes':len(ctrl.stdout)})
    return {'forced_registered_errors':failures,'invalid_filter':malformed}


def predictor_oracle(build, directory, sanitized):
    cc = next(s.removeprefix('CC=') for s in config(build) if s.startswith('CC='))
    exe = directory / ('predictor-sanitized' if sanitized else 'predictor')
    run(cc, '-std=c11', '-O3', *(SAN if sanitized else []), '-I', HERE, HERE/'png_predictor_check.c',
        build.parent/'link/libvive_png.a', '-o', exe)
    return run(exe).decode().splitlines()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stock-build',type=Path,default=OUT/'stock')
    p.add_argument('--vive-build',type=Path,default=OUT/'vive')
    p.add_argument('--sanitized-build',type=Path)
    p.add_argument('--native-c',type=Path,default=REPO/'core/.lake/build/bin/nativeC')
    p.add_argument('--report',type=Path)
    args=p.parse_args(); stock, checked = args.stock_build.resolve(), args.vive_build.resolve()
    report = {'ffmpeg_release':RELEASE,'ffmpeg_source_revision':REVISION,'builds':{},'fate_targets':list(FATE)}
    with tempfile.TemporaryDirectory(prefix='vive-png-upstream-') as folder:
        tmp = Path(folder)
        report['builds']['stock'] = verify_build(stock,False)
        report['builds']['vive'] = verify_build(checked,True)
        report['fate_cross_decoding'] = cross_fate(stock,checked)
        report['direct'] = direct(library(args.native_c.resolve(),os.environ.get('CC','cc'),tmp))
        report['predictor_oracle'] = predictor_oracle(checked,tmp,False)
        fixtures = images(stock/'ffmpeg',checked/'ffmpeg',tmp)
        report['images'] = fixtures
        traced = traced_exe(checked,tmp,False)
        report['registered_trace'] = check_trace(traced,tmp,fixtures)
        report['errors'] = negatives(stock/'ffmpeg',checked/'ffmpeg',traced,tmp)
        if args.sanitized_build:
            san = args.sanitized_build.resolve()
            os.environ['ASAN_OPTIONS'] = f'halt_on_error=1:log_path={tmp}/asan'
            os.environ['UBSAN_OPTIONS'] = f'halt_on_error=1:log_path={tmp}/ubsan'
            report['builds']['sanitized_vive'] = verify_build(san,True,True)
            assert predictor_oracle(san,tmp,True) == report['predictor_oracle']
            assert images(stock/'ffmpeg',san/'ffmpeg',tmp) == fixtures
            traced = traced_exe(san,tmp,True)
            assert check_trace(traced,tmp,fixtures) == report['registered_trace']
            assert negatives(stock/'ffmpeg',san/'ffmpeg',traced,tmp) == report['errors']
            logs = list(tmp.glob('asan.*')) + list(tmp.glob('ubsan.*'))
            assert not logs,[f.read_text() for f in logs]
            report['sanitizers'] = ['address','undefined']
    if args.report: args.report.write_text(json.dumps(report,indent=2)+'\n')
    print(f"Registered PNG and APNG matched {len(fixtures)} complete images, 39 FATE images and both callback/error routes.")


if __name__ == '__main__': main()
