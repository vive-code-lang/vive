#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Observe the R51 VC-3 quantization caller and the registered fixed-address object swaps."""
import argparse
import ctypes as C
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import time
import zlib

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'video'))
from host import host, ticks, activity, idle_enough

NAMES = ('private', 'public', 'mask', 'map', 'pairs', 'pair-map')
FILMS = ('hd-1080-10.dnxhd', 'hr-444.dnxhd', 'hd-interlaced.dnxhd', 'tall-1536.dnxhd')


def direct_library(path):
    lib = C.CDLL(str(path))
    lib.td_weights.argtypes = [C.c_int, C.c_void_p]
    lib.td_weights.restype = C.c_int
    lib.td_expected.argtypes = [C.c_int, C.c_int, C.c_void_p]
    lib.td_expected.restype = None
    lib.td_clock.argtypes = [C.c_int] * 4 + [C.POINTER(C.c_uint64)]
    lib.td_clock.restype = C.c_uint64
    lib.vive_dnxhd_scale_weights.argtypes = [C.c_void_p, C.c_size_t, C.c_void_p, C.c_size_t, C.c_uint64, C.c_uint64]
    lib.vive_dnxhd_scale_weights.restype = C.c_bool
    return lib


def qualify_tables(libs):
    oracle = next(iter(libs.values()))
    weights = (C.c_ubyte * 128)()
    expected = (C.c_int32 * 128)()
    out = (C.c_ubyte * 288)()
    guard = bytes([0xa5]) * 16
    cids, count = [], 0
    for cid in range(1230, 1280):
        if not oracle.td_weights(cid, weights):
            continue
        cids.append(cid)
        for q in range(2048):
            oracle.td_expected(cid, q, expected)
            for big in (0, 1):
                endian = 'big' if big else 'little'
                words = b''.join(int(value).to_bytes(4, endian) for value in expected)
                for plane in (0, 1):
                    reference = guard + words[plane*256:(plane+1)*256] + guard
                    for arm, lib in libs.items():
                        C.memset(out, 0xa5, len(out))
                        if not lib.vive_dnxhd_scale_weights(C.byref(weights, 64*plane),64,C.byref(out,16),256,q,big) or bytes(out) != reference:
                            raise ValueError(f'{arm} differs at CID {cid}, qscale {q}, plane {plane}, order {big}')
                        count += 1
    data = bytes((i*37+13)&255 for i in range(600))
    boundaries = [(1,64,65,256,2047,True), (270,64,14,256,99,True), (3,64,65,256,8,False),
                  (65,64,23,256,8,False), (1,64,1,256,8,False), (3,63,124,256,7,False),
                  (3,64,124,255,7,False), (3,0,124,256,7,False), (3,64,124,256,2048,False)]
    for arm, lib in libs.items():
        for a,n,b,m,q,allowed in boundaries:
            allocation = (C.c_ubyte*len(data)).from_buffer_copy(data)
            ok = lib.vive_dnxhd_scale_weights(C.byref(allocation,a),n,C.byref(allocation,b),m,q,0)
            expected_bytes = bytearray(data)
            if allowed:
                expected_bytes[b:b+256] = b''.join((x*q).to_bytes(4,'little') for x in data[a:a+64])
            if ok != allowed or bytes(allocation) != expected_bytes:
                raise ValueError(f'{arm} failed the overlapping/short-view check')
    return {'cids': cids, 'full_tables_with_guards': count, 'admission_cases': len(boundaries)*len(libs)}


def cohorts(arms, sample, metadata, seeds, rounds):
    results = []
    for seed in seeds:
        order = list(arms)
        random.Random(seed).shuffle(order)
        groups, admitted = [], 0
        while admitted < rounds:
            start = ticks(metadata['siblings'])
            pivot = (admitted//2) % len(order)
            rotation = order[pivot:] + order[:pivot]
            if admitted % 2:
                rotation.reverse()
            rows = {arm: sample(arm) for arm in rotation}
            sibling = activity(start, ticks(metadata['siblings']))
            accepted = idle_enough(sibling, .90)
            groups.append({'order': rotation, 'arms': rows, 'sibling': sibling, 'admitted': accepted})
            admitted += accepted
        results.append({'seed': seed, 'groups': groups})
    return results


def direct(a, metadata):
    if a.capsule:
        paths = {n:a.capsule/'direct/official'/(n+'.so') for n in NAMES}
    else:
        from public_products import direct as prepare
        paths = prepare(a.cache,a.output.parent/'direct-products',a.cc)
    libs = {n:direct_library(path) for n,path in paths.items()}
    checks = qualify_tables(libs)
    cells = {}
    for cid in (1235,1274):
        for holds in (0,1):
            witness = None
            def measure(name):
                nonlocal witness
                receipt = (C.c_uint64*2)()
                lib = next(iter(libs.values())) if name == 'c' else libs[name]
                ns = lib.td_clock(name != 'c', cid, holds, a.iterations, receipt)
                values = list(receipt)
                if witness is None:
                    witness = values
                if not ns or values != witness:
                    raise ValueError('The VC-3 macroblock update count or indexed luma/chroma sum changed')
                return {'operation_ns': ns, 'macroblocks': a.iterations, 'changes': values[1], 'sum': values[0]}
            cells[f'{cid}-held-{holds}'] = cohorts(['c',*libs], measure, metadata, a.seed, a.rounds)
    return {'qualification': checks, 'cells': cells}


def run(command):
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        start=time.monotonic_ns()
        proc=subprocess.Popen(command,stdout=out,stderr=err)
        _,status,usage=os.wait4(proc.pid,0)
        wall=time.monotonic_ns()-start
        proc.returncode=os.waitstatus_to_exitcode(status)
        out.seek(0);err.seek(0)
        diagnostic=err.read()
        if proc.returncode:
            raise ValueError(f'{command[0]} exited {proc.returncode}: {diagnostic.decode(errors="replace")[-500:]}')
        return out.read(), diagnostic, {'process_wall_ns':wall,'user_ns':round(usage.ru_utime*1e9),
                'system_ns':round(usage.ru_stime*1e9),'minor_faults':usage.ru_minflt,
                'major_faults':usage.ru_majflt,'voluntary':usage.ru_nvcsw,'involuntary':usage.ru_nivcsw}


def symbols(executable):
    rows = subprocess.check_output(['nm','-n','--defined-only',executable],text=True).splitlines()
    return [(p[2],p[0]) for row in rows if len(p:=row.split())==3 and p[1] in ('t','T')]


def public_registered(a,metadata):
    from public_products import fixed, locations
    root,_=locations(a.cache)
    if a.mode=='fixed-address':
        programs,width=fixed(a.cache,a.output.parent/'fixed-products',a.cc)
        all_symbols={n:set(symbols(p)) for n,p in programs.items()}
        common=set.intersection(*all_symbols.values())
        original_names=set.intersection(*[{name for name,_ in rows} for rows in all_symbols.values()])
        common_names={name for name,_ in common}
        moved=original_names-common_names
        allowed=set()
        for arm in programs:
            from public_products import weight_object
            allowed.update(name for name,_ in symbols(weight_object(root,arm)))
        if moved-allowed:
            raise ValueError(f'Unrelated registered symbols moved: {sorted(moved-allowed)[:12]}')
        layout={'matched_text_addresses':len(common),'padded_row_text_bytes':width,
                'changed_row_symbols':sorted(moved),'variants':list(programs)}
    else:
        programs={n:root/n/'registered' for n in ('stock','previous','before','after')}
        layout={}
    movies={name:Path(path) for name,path in (item.split('=',1) for item in a.input)}
    checks={}
    with tempfile.TemporaryDirectory(prefix='vc3-public-fixed-') as tmp:
        pixels=Path(tmp)/'frame'
        for name,movie in movies.items():
            run([root/'stock/registered',movie,'3','1',pixels])
            reference=pixels.read_bytes()
            for arm,exe in programs.items():
                run([exe,movie,'3','1',pixels])
                if not reference or pixels.read_bytes()!=reference:
                    raise ValueError(f'{arm} changed full VC-3 output for {name}')
            checks[name]={'active_bytes':len(reference),'crc32':f'{zlib.crc32(reference):08x}'}
    clock_films=movies
    if a.mode=='original-decoder' and not a.all_films:
        representative='tall' if 'tall' in movies else next(iter(movies))
        clock_films={representative:movies[representative]}
    cells={}
    for name,movie in clock_films.items():
        expected=None
        def measure(arm):
            nonlocal expected
            out,_,usage=run([programs[arm],movie,'3',str(a.passes),'-'])
            warm,count,ns=map(int,out.split())
            if expected is None: expected=(warm,count)
            if (warm,count)!=expected or not ns:
                raise ValueError('Source-built VC-3 registration returned an incomplete clock')
            return {'operation_ns':ns,'warm_frames':warm,'frames':count,**usage}
        cells[name]=cohorts(programs,measure,metadata,a.seed,a.rounds)
    return {'qualification':checks,'layout':layout,'cells':cells}


def registered(a, metadata):
    if not a.capsule:
        return public_registered(a,metadata)
    if a.mode == 'fixed-address':
        folder = a.capsule/'crossed/official'
        programs = {f.name:f/'decode' for f in sorted(folder.iterdir()) if (f/'decode').is_file()}
        original = json.loads((a.capsule/'receipts/official-layout.json').read_text())
        expected = {tuple(item) for item in original['symbols']}
        for arm, exe in programs.items():
            if not expected.issubset(symbols(exe)):
                raise ValueError(f'{arm} moved an original text symbol')
        layout = {'matched_text_addresses': len(expected), 'variants': list(programs)}
    else:
        folder = a.capsule/'actors/official'
        programs = {n:folder/n/'decode' for n in ('c','vive','public-provider')}
        layout = {}
    media = a.capsule/'card/films/official'
    movies = [media/name for name in FILMS]
    checks = {}
    with tempfile.TemporaryDirectory(prefix='vc3-registered-') as temporary:
        pixels = Path(temporary)/'frames'
        references = {'native':a.capsule/'actors/official/c/decode',**programs}
        for film in movies:
            reference = None
            for arm, exe in references.items():
                out, err, _ = run([exe,'damage','0','1',film,pixels])
                log = (out,err)
                data = pixels.read_bytes()
                if reference is None:
                    reference = (data,log)
                if not data or reference != (data,log):
                    raise ValueError(f'{arm} changed registered VC-3 pixels/history for {film.name}')
            checks[film.name] = {'active_bytes':len(data),'crc32':f'{zlib.crc32(data):08x}'}
    expected = None
    def measure(arm):
        nonlocal expected
        out, _, usage = run([programs[arm],'clock',str(a.passes),*movies])
        warm,count,ns = map(int,out.split())
        if expected is None:
            expected = warm
        if warm != expected or count != warm*a.passes or not ns:
            raise ValueError('Registered VC-3 clock did not consume every preloaded frame')
        return {'operation_ns':ns,'warm_frames':warm,'frames':count,**usage}
    return {'qualification':checks,'layout':layout,'cohorts':cohorts(programs,measure,metadata,a.seed,a.rounds)}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=('direct','fixed-address','original-decoder'))
    source=p.add_mutually_exclusive_group(required=True)
    source.add_argument('--capsule',type=Path,help='unpacked original raw reservation directory')
    source.add_argument('--cache',type=Path,help='source-built ffmpeg-port-vc3-weights products')
    p.add_argument('--input',action='append',default=[],metavar='NAME=MOVIE')
    p.add_argument('--cc',default='clang-18')
    p.add_argument('--cpu',type=int,required=True)
    p.add_argument('--seed',type=int,action='append')
    p.add_argument('--rounds',type=int,default=8)
    p.add_argument('--iterations',type=int,default=65536)
    p.add_argument('--passes',type=int,default=2)
    p.add_argument('--all-films',action='store_true',help='time each source-built original-decoder film after checking all supplied outputs')
    p.add_argument('--output',type=Path,required=True)
    a=p.parse_args();a.seed=a.seed or [8911,31891]
    if a.cache and a.mode!='direct' and not a.input: p.error('source-built decoder qualification needs --input NAME=MOVIE')
    metadata=host(a.cpu, a.cc);os.sched_setaffinity(0,{a.cpu})
    result=direct(a,metadata) if a.mode=='direct' else registered(a,metadata)
    a.output.parent.mkdir(parents=True,exist_ok=True)
    a.output.write_text(json.dumps({'mode':a.mode,'host':metadata,**result},indent=2)+'\n')

if __name__=='__main__':
    main()
