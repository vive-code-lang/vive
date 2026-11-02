"""Clock the marked keep call with the selected compiler and matched Clang++ root."""
import argparse
from collections import deque
from itertools import product
import json
import os
from pathlib import Path
import random
import re
import resource
from statistics import median
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from current_keep import REVISIONS
from prepare import BENCH, CC, CXX, FLAGS, HERE, MARKER, ROOT, prepare
from run import expected
sys.path.insert(0, str(HERE.parents[1] / 'ffmpeg'))
from sibling_ticks import sample, sibling_of


def symbol(file):
    symbols = subprocess.check_output(['nm', '-S', '--defined-only', file], text=True)
    row, = [line.split() for line in symbols.splitlines() if line.split()[-1:] == [MARKER]]
    address, size = (int(x, 16) for x in row[:2])
    sections = subprocess.check_output(['readelf', '-W', '-S', file], text=True)
    match = re.search(r'\[\s*\d+\]\s+\.text\s+\S+\s+([\da-fA-F]+)\s+([\da-fA-F]+)', sections)
    base, offset = (int(x, 16) for x in match.groups())
    with file.open('rb') as f:
        f.seek(offset + address - base)
        return address, f.read(size)


def actors(cache, repo, lake, out):
    rev = REVISIONS['after']
    core, source, products = prepare(cache/'after', repo, lake, rev, rev)
    driver = out/'clock.o'
    subprocess.run([CC, *FLAGS, '-std=c11', '-c', HERE/'keep_clock.c', '-o', driver], check=True)
    bindings = []
    for kind, role in product(('word', 'owner'), ('vive', 'clang')):
        dest = out/kind
        dest.mkdir(exist_ok=True)
        if role == 'vive':
            unit = (products/kind/'outlined.c').read_text()
            site = r'(L\d+: )if \((xatu_map_filter_region\([^;\n]*\))\) goto (L\d+); goto (L\d+);'
            unit, count = re.subn(site, r'\1map_clock_begin(); int kept=\2; map_clock_end(); if (kept) goto \3; goto \4;', unit)
            if count != 1: raise ValueError('Expected one checked filter call')
            unit = 'void map_clock_begin(void); void map_clock_end(void);\n' + unit
            cc, flags, path = CC, ['-std=c11', '-I', core/'runtime'], dest/'timed.c'
        else:
            unit = (source/BENCH/'cost.cpp').read_text()
            call = 'xatu_map_filter_region(table,mode,n,visited,erased,sum);'
            if unit.count(call) != 1: raise ValueError('Expected one Clang++ filter call')
            unit = 'extern "C" void map_clock_begin(void); extern "C" void map_clock_end(void);\n' + unit.replace(call, 'map_clock_begin(); '+call+' map_clock_end();')
            cc, flags, path = CXX, ['-std=c++20', '-stdlib=libstdc++'] + (['-DOWNED'] if kind=='owner' else []), dest/'timed.cpp'
        path.write_text(unit)
        obj, exe = dest/(role+'.o'), dest/role
        subprocess.run([cc, *FLAGS, *flags, '-c', path, '-o', obj], check=True)
        subprocess.run([cc, obj, driver, '-pthread', '-ldl', '-lm', '-o', exe], check=True)
        _, original = symbol(products/kind/(role+'.o'))
        if symbol(obj)[1] != original: raise ValueError((kind,role,'timer changed filter object code'))
        address, body = symbol(exe)
        bindings.append(dict(kind=kind,role=role,object_bytes=len(original),linked_bytes=len(body),
                             entry_mod64=address%64,unchanged_object_code=True))
    return bindings


def observe(out, kind, sparse, role, repeats, sibling):
    argv = [out/kind/role, str(sparse), str(repeats)]
    ticks = sample(sibling)[0]
    used = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.monotonic_ns()
    result, elapsed = map(int, subprocess.check_output(argv, text=True).split())
    wall = time.monotonic_ns() - start
    current = resource.getrusage(resource.RUSAGE_CHILDREN)
    cpu = current.ru_utime + current.ru_stime - used.ru_utime - used.ru_stime
    if result != expected(65536,0)*repeats % 2**64: raise ValueError((kind,sparse,role,result))
    return dict(kind=kind,sparse=sparse,role=role,calls=repeats,elapsed_ns=elapsed,wall_ns=wall,
                cpu_wall=cpu*1e9/wall,sibling_ticks=sample(sibling)[0]-ticks,result=result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cache', required=True, type=Path)
    parser.add_argument('--artifacts', required=True, type=Path)
    parser.add_argument('--repo', type=Path, default=ROOT)
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--cpu', required=True, type=int)
    args = parser.parse_args()
    out = args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=True)
    bindings = actors(args.cache.resolve(), args.repo, args.lake, out)
    os.sched_setaffinity(0, {args.cpu})
    sibling = sibling_of(args.cpu)
    if sibling is None: raise ValueError('This paired clock requires an observable SMT sibling')
    groups, summaries = [], []
    for seed in (82101,38219):
        jobs = list(product(('word','owner'), (0,1), range(8)))
        random.Random(seed).shuffle(jobs)
        queue = deque(jobs)
        while queue:
            kind,sparse,block = queue.popleft()
            order = ('vive','clang') if block%2==0 else ('clang','vive')
            rows = [observe(out,kind,sparse,role,16,sibling) for role in order]
            admitted = all(r['cpu_wall']>=.98 and r['sibling_ticks']==0 for r in rows)
            groups.append(dict(seed=seed,kind=kind,sparse=sparse,block=block,admitted=admitted,subjects=rows))
            if not admitted: queue.append((kind,sparse,block))
        for kind,sparse in product(('word','owner'),(0,1)):
            samples = [{r['role']:r['elapsed_ns']/r['calls'] for r in g['subjects']} for g in groups
                       if g['seed']==seed and g['kind']==kind and g['sparse']==sparse and g['admitted']]
            summaries.append(dict(seed=seed,kind=kind,sparse=sparse,pairs=len(samples),
                                  vive_ns=median(x['vive'] for x in samples),clang_ns=median(x['clang'] for x in samples),
                                  paired_ratio=median(x['vive']/x['clang'] for x in samples)))
    (out/'clock.json').write_text(json.dumps(dict(cpu=args.cpu,sibling=sibling,bindings=bindings,groups=groups,
                                                  paired=summaries),indent=2)+'\n')
    print([(x['kind'],x['sparse'],round(x['paired_ratio'],3)) for x in summaries])


if __name__=='__main__':
    main()
