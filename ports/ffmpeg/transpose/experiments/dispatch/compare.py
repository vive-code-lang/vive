#!/usr/bin/env python3
"""Qualify and optionally time four registered AVFilter transpose arms."""
import argparse
import csv
import importlib.util
from datetime import datetime, timezone
from itertools import pairwise
import json
import os
from pathlib import Path
import platform
import random
import re
import statistics
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
TRANSPOSE = 'ports/ffmpeg/transpose/'

PIN = '536fbd2974fa9a665ce9719927873809a018ca87'
CORE_PIN = 'fc5d5d5307b5efda65744ae73528238c06740a34'
DISPATCH_PIN = '7caa2bb5b22d988091ae6a1234f7f43556baf35a'
ARMS = ('stock', 'baseline', 'rows', 'packed')
WILLIAMS = ((0, 1, 3, 2), (1, 2, 0, 3), (2, 3, 1, 0), (3, 0, 2, 1))


def save(path, data):
    if path.exists():
        if path.read_bytes() != data:
            raise ValueError(f'input changed since first admission: {path}; choose a new --out')
    else:
        path.write_bytes(data)


def json_file(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')


def git_file(path, revision=PIN):
    return subprocess.check_output(['git','show',f'{revision}:{path}'], cwd=ROOT)


def study_source(arm):
    if arm == 'baseline':
        return git_file(TRANSPOSE + 'transpose.vive')
    return git_file(TRANSPOSE + f'experiments/dispatch/{arm}.vive', DISPATCH_PIN)


def pinned_harness(out):
    # Use the exact bench.c, process helpers and FFmpeg link helper from the first release.
    port = out/'pinned/ports/ffmpeg/transpose'
    port.mkdir(parents=True,exist_ok=True)
    for name in ('bench.c','bench.py'):
        save(port/name,git_file(TRANSPOSE+name))
    upstream=port.parent/'upstream'
    upstream.mkdir(exist_ok=True)
    save(upstream/'avclient.py',git_file('ports/ffmpeg/upstream/avclient.py'))
    spec=importlib.util.spec_from_file_location('transpose_baseline_bench', port/'bench.py')
    bench=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(bench)
    return bench


def nm(path, *flags):
    return subprocess.check_output(['nm', *flags, path], text=True)


def apple_provider(path):
    lines = path.read_text().splitlines()
    objects = {}
    in_objects = False
    for line in lines:
        if line == '# Object files:':
            in_objects = True
        elif line.startswith('#'):
            in_objects = False
        elif in_objects:
            match = re.match(r'^\[\s*(\d+)\]\s+(.+)', line)
            if match:
                objects[int(match[1])] = match[2]
        match = re.search(r'\[\s*(\d+)\]\s+_vive_transpose_slice$', line)
        if match:
            return objects[int(match[1])]
    return None


def link_provider(path, output):
    if sys.platform == 'darwin':
        return apple_provider(path)
    # GNU ld and lld trace the defining object while emitting the full link map.
    for line in output.splitlines():
        if line.endswith(': definition of vive_transpose_slice'):
            return line.removesuffix(': definition of vive_transpose_slice').split(': ')[-1].strip()
    return None


def compiler_inputs(a):
    p = a.out / 'prepared'
    p.mkdir(parents=True,exist_ok=True)
    generated = {}
    command = {}
    for arm in ARMS[1:]:
        source = p/(arm+'.vive')
        save(source, study_source(arm))
        c, obj = p/(arm+'.c'), p/(arm+'.o')
        export = [str(a.native_c),'export',str(source),'transpose_slice','vive_transpose_slice']
        save(c,subprocess.check_output(export))
        if arm=='baseline' and c.read_bytes() != a.baseline_c.read_bytes():
            raise ValueError('published baseline C differs from fresh exact-compiler output')
        cc = [a.cc,'-std=c11','-O3','-fPIC','-I',str(a.runtime),'-c',str(c),'-o',str(obj)]
        subprocess.run(cc,check=True)
        symbols = [line.split()[-1] for line in nm(obj,'-g','--defined-only').splitlines()]
        if [s.lstrip('_') for s in symbols] != ['vive_transpose_slice']:
            raise ValueError(f'{obj}: non-isolated definitions: {symbols}')
        command[arm] = dict(export=export, cc=cc, sole_external_definition=symbols)
        generated[arm] = obj
    return p,generated,command


def clients(a, bench):
    p, generated, commands = compiler_inputs(a)
    bins = {}
    versions = {arm: subprocess.check_output([b/'ffmpeg','-version'], text=True).splitlines()[:3]
                for arm,b in (('stock',a.stock),('vive',a.candidate))}
    if any(not s[0].startswith('ffmpeg version 8.1.1 ') for s in versions.values()):
        raise ValueError(versions)
    if '--enable-libvive-transpose' in versions['stock'][2] or '--enable-libvive-transpose' not in versions['vive'][2]:
        raise ValueError('mismatched FFmpeg builds')
    options = bench.configurations(versions)
    links = {}
    for arm in ARMS:
        build = a.stock if arm=='stock' else a.candidate
        callsites = [l for l in nm(build/'libavfilter/vf_transpose.o','-u').splitlines() if 'vive_' in l]
        if [l.split()[-1].lstrip('_') for l in callsites] != ([] if arm=='stock' else ['vive_transpose_slice']):
            raise ValueError((arm,callsites))
        link = bench.client_link(build)
        original = list(link)
        target = p/(arm+'-graph')
        mapfile = p/(arm+'.link-map')
        i = link.index('ffprobe_g')
        map_flags = [f'-Wl,-map,{mapfile}'] if sys.platform=='darwin' else [
                    f'-Wl,-Map,{mapfile}','-Wl,--trace-symbol,vive_transpose_slice']
        common = [str(target), *map_flags, '-std=c11','-O3','-I',str(build),
                  '-I',str((build/'src').resolve()),str(bench.HERE/'bench.c')]
        if arm in ('rows','packed'):
            common.append(str(generated[arm]))
        link[i:i+1] = common
        proc = subprocess.run(link,cwd=build,check=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        provider = link_provider(mapfile,proc.stdout)
        definitions = [l for l in nm(target,'-g','--defined-only').splitlines()
                       if l.split()[-1].lstrip('_')=='vive_transpose_slice']
        if len(definitions) != (arm != 'stock'):
            raise ValueError((arm,definitions))
        if arm == 'stock' and provider is not None:
            raise ValueError((arm,provider))
        if arm == 'baseline' and not (provider and 'libvive_transpose.a' in provider and 'transpose.o' in provider):
            raise ValueError((arm,provider))
        if arm in ('rows','packed') and provider != str(generated[arm]):
            raise ValueError((arm,provider))
        links[arm] = dict(actual_argv=link, ffprobe_link_template=original, symbol_source=provider,
                          registered_object=str(build/'libavfilter/vf_transpose.o'), registered_imports=callsites)
        bins[arm] = target
    return bins, dict(ffmpeg_pin=bench.FFMPEG_REVISION, baseline=PIN, dispatch=DISPATCH_PIN, core=CORE_PIN, native_objects=commands,
                      ffmpeg=versions, candidate_only_options=options, link=links)


def qualify(bins, bench):
    evidence = []
    for case in bench.CASES:
        stock = None
        for arm in ARMS:
            raw = subprocess.check_output(bench.workload(bins[arm],case,0))
            if len(raw) != 2*bench.active_bytes(case):
                raise ValueError((arm,case,'incorrect byte count'))
            if arm=='stock':
                stock=raw
            elif raw!=stock:
                raise ValueError((arm,case,'visible pixels differ'))
        fmt,(w,h),d = case
        evidence.append(dict(format=fmt,width=w,height=h,direction=d,frames=2,visible_bytes=len(stock)))
    return evidence


def orders(rng, cases):
    result={c:[] for c in cases}
    for case in cases:
        for _ in range(3):
            arms=rng.sample(ARMS,len(ARMS))
            seqs = [tuple(arms[i] for i in row) for row in WILLIAMS]
            rng.shuffle(seqs)
            result[case].extend(seqs)
        order=result[case]
        assert all(sum(s[p]==a for s in order)==3 for p in range(4) for a in ARMS)
        assert all(sum((a,b) in tuple(pairwise(s)) for s in order)==3 for a in ARMS for b in ARMS if a!=b)
    return result


def quant(values):
    q1,_,q3 = statistics.quantiles(values,n=4,method='inclusive')
    return dict(median=statistics.median(values),iqr=[q1,q3])


def measure(a, bins, bench):
    rng = random.Random(a.seed)
    seqs = orders(rng, bench.CASES)
    samples={c:[] for c in bench.CASES}
    sequence=0
    start=datetime.now(timezone.utc).isoformat()
    load_before=os.getloadavg()
    with (a.out/'samples.tsv').open('x',newline='') as out:
        wr = csv.writer(out,delimiter='\t',lineterminator='\n')
        wr.writerow(('sequence','block','within_block','arm','format','width','height','direction','frames','elapsed_ns'))
        for b in range(12):
            for case in rng.sample(bench.CASES,len(bench.CASES)):
                fmt,(w,h),d = case
                frames=max(4,(4000000+w*h-1)//(w*h))
                times={}
                for pos,arm in enumerate(seqs[case][b]):
                    ns=int(subprocess.check_output(bench.workload(bins[arm],case,frames)))
                    if ns<=0: raise ValueError((case,arm,ns))
                    wr.writerow((sequence,b,pos,arm,fmt,w,h,d,frames,ns)); out.flush()
                    times[arm]=ns/frames
                    sequence+=1
                samples[case].append(times)
    finish=datetime.now(timezone.utc).isoformat()
    load_after=os.getloadavg()
    cells=[]
    for (fmt,(w,h),d),blocks in samples.items():
        cells.append(dict(format=fmt,width=w,height=h,direction=d,
                          ms_frame={a:quant([b[a]/1e6 for b in blocks]) for a in ARMS},
                          paired_ratios={f'{numerator}/{denom}':quant([b[numerator]/b[denom] for b in blocks])
                                         for denom,numerators in [('stock',ARMS[1:]),('baseline',ARMS[2:]),('rows',('packed',))]
                                         for numerator in numerators}))
    return dict(start_utc=start,finish_utc=finish,seed=a.seed,blocks=12,row_count=sequence,
                processor=(subprocess.check_output(['sysctl','-n','machdep.cpu.brand_string'],text=True).strip()
                           if sys.platform=='darwin' else platform.processor() or platform.machine()),
                platform=platform.platform(),logical_cpus=os.cpu_count(),
                affinity=sorted(os.sched_getaffinity(0)) if hasattr(os,'sched_getaffinity') else None,graph_threads=1,
                load_before=load_before,load_after=load_after,cases=cells,
                method='Four-arm within-cell Williams crossover. Three independently permuted four-block designs per case, 12 blocks total. All timings come from bench.c CLOCK_MONOTONIC inside each warm graph process. Medians and inclusive IQRs of within-block ratios.')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stock',type=Path,required=True,help='pinned unmodified FFmpeg build')
    parser.add_argument('--candidate',type=Path,required=True,help='FFmpeg build with the published checked filter')
    parser.add_argument('--native-c',type=Path,required=True)
    parser.add_argument('--runtime',type=Path,required=True)
    parser.add_argument('--baseline-c',type=Path,help='registered baseline export; default is ../link/transpose.c beside the candidate build')
    parser.add_argument('--cc',default='cc',help='compiler matching the FFmpeg build')
    parser.add_argument('--out',type=Path,required=True,help='fresh directory outside this packet')
    parser.add_argument('--seed',type=int,default=23908)
    parser.add_argument('--measure',action='store_true',help='collect new observations after a fresh byte admission')
    a=parser.parse_args()
    if sys.platform not in ('darwin','linux'):
        parser.error('registered link verification supports macOS or Linux')
    a.native_c,a.runtime,a.stock,a.candidate,a.out=[p.resolve() for p in
        (a.native_c,a.runtime,a.stock,a.candidate,a.out)]
    a.baseline_c=(a.baseline_c or a.candidate.parent/'link/transpose.c').resolve()
    if a.out==HERE or HERE in a.out.parents:
        parser.error('choose an output directory outside the published packet')
    bench=pinned_harness(a.out)
    if a.measure and (a.out/'samples.tsv').exists():
        parser.error('raw samples already exist; preserve this cohort and choose another --out')
    if a.measure and (a.out/'admission.json').exists():
        # Keep the exact clients and native objects already qualified by both workers.
        prepared=a.out/'prepared'
        bins={arm:prepared/(arm+'-graph') for arm in ARMS}
        provenance=json.loads((a.out/'provenance.json').read_text())
        assert provenance['native_objects']['packed']['export'][0]==str(a.native_c)
        for arm in ARMS:
            build=a.stock if arm=='stock' else a.candidate
            assert provenance['link'][arm]['registered_object']==str(build/'libavfilter/vf_transpose.o')
        for arm in ('rows','packed'):
            assert (prepared/(arm+'.vive')).read_bytes()==study_source(arm)
        assert qualify(bins,bench)==json.loads((a.out/'admission.json').read_text())['cases']
    else:
        bins,provenance=clients(a,bench)
        admission=qualify(bins,bench)
        json_file(a.out/'provenance.json',provenance)
        json_file(a.out/'admission.json',dict(arms=ARMS, cases=admission,
                visible_bytes_per_arm=sum(c['visible_bytes'] for c in admission)))
    print('All four registered arms passed the same 12 pixel and clock cases.',flush=True)
    if a.measure:
        result=measure(a,bins,bench)
        json_file(a.out/'results.json',result)
        print(result['start_utc'],result['finish_utc'],result['row_count'],'rows',flush=True)


if __name__=='__main__':
    main()
