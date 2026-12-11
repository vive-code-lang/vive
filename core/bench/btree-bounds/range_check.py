"""Compare complete double-ended range histories and allocation-failure recovery."""
import argparse
from collections import deque
import itertools
import os
from pathlib import Path
import random
import subprocess
import tempfile

from check import Call, check_calls, CORE, HERE, NATIVE, MASK, build, keys


def fold(h, key, set_range):
    h = (h * 33 + key) & MASK
    return h if set_range else ((h * 33 + key) * 33 + (key ^ 90)) & MASK


def oracle(c, set_range=False):
    n, _, prune, lo, hi, flags, mask, limit, crash = c
    both = flags & 3 == 3
    if both and keys(n,prune) and (lo > hi or (lo == hi and flags & 12 == 12)):
        return 'invalid', 0
    data = deque(k for k in keys(n,prune)
                 if (flags & 1 == 0 or (k > lo if flags & 4 else k >= lo))
                 and (flags & 2 == 0 or (k < hi if flags & 8 else k <= hi)))
    h = 7
    first = None
    for i in range(min(limit,len(data))):
        k = data.pop() if (mask >> (i % 64)) & 1 else data.popleft()
        if first is None:
            if crash == 1:
                return 'fault', 0
            first = k
        h = fold(h,k,set_range)
    if first is not None:
        h = fold(h,first,set_range)
    return 'ok', h


def corpus():
    rng = random.Random(761013)
    result = []
    for n in (0,1,4,9,10,23,64,97,257):
        points = (0,1,3,n,max(0,3*n-6),3*n+2,MASK-1,MASK)
        ends = [(a,b) for a in points for b in points]
        for mode, prune, flags in itertools.product(range(2),range(2),range(16)):
            for j,(lo,hi) in enumerate(rng.sample(ends,9)):
                mask = (0,MASK,0xaaaaaaaaaaaaaaaa,rng.getrandbits(64))[j%4]
                limit = (0,1,2,n//2,n,n+2,MASK)[(j+flags)%7]
                result.append((n,mode,prune,lo,hi,flags,mask,limit,int(j==8 and flags%2==1)))
            # Every shape through exhaustion and both roots of a split tree.
            result.append((n,mode,prune,0,MASK,flags,0xa5a5a5a5a5a5a5a5,MASK,0))
    return result


def compile_range(tmp, sanitize, trace, entry):
    (tmp/'unit.c').write_bytes(subprocess.check_output([NATIVE,'export',HERE/'bounds.vive',entry,'vive_range']))
    flags = ['-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer'] if sanitize else []
    if trace:flags.append('-DTRACE')
    binary = tmp/('trace' if trace else 'range')
    subprocess.run([os.getenv('CC','cc'),'-std=c11','-O2',*flags,'-I',tmp,'-I',CORE/'runtime',HERE/'range_host.c','-o',binary],check=True)
    return binary


def outputs(exe, inputs):
    return subprocess.check_output([exe],text=True,input=''.join(' '.join(map(str,c))+'\n' for c in inputs)).splitlines()


def trace_histories(tmp,sanitize,directional,entry,set_range):
    exe = compile_range(tmp,sanitize,True,entry)
    baseline = build(tmp,'set_build_only' if set_range else 'build_only',sanitize,True)
    trees = list(itertools.product((0,1,9,23,35),range(2),range(2)))
    counts = outputs(baseline,((*tree,0,0,-1) for tree in trees))
    build_counts = {tree:int(row.split()[2]) for tree,row in zip(trees,counts,strict=True)}
    build_cases = [(*tree,0,0,d) for tree,builds in build_counts.items() for d in range(-1,builds+4)]
    base = dict(zip(build_cases,outputs(baseline,build_cases),strict=True))

    checks = []
    for tree,builds in build_counts.items():
        n,_,prune = tree
        extra = (1 if directional else 2) if keys(n,prune) else 0
        for shape in range(3 if directional else 4):
            mask = (MASK if shape==2 else 0) if directional else 0xa35
            prefix = (*tree,0,MASK,shape,mask,4)
            expected = oracle((*prefix,0),set_range)[1]
            for crash,d in itertools.product((0,2),range(-1,builds+4)):
                checks.append(((*prefix,crash,d),expected,builds,extra))

    views = outputs(exe,(case for case,_,_,_ in checks))
    for (case,expected,builds,extra),view in zip(checks,views,strict=True):
        crash,d = case[-2:]
        a = base[(*case[:3],0,0,d)]
        build_ok,_,attempts,*release = a.split()
        ok,h,calls,*observed = view.split()
        path_failure = builds <= d < builds+extra
        assert int(ok)==(int(build_ok) and (not path_failure or crash==2)),(case,view,a)
        assert int(h)==(expected if int(ok) else 0)
        if not int(build_ok):
            assert calls==attempts and observed==release
        else:
            expected_calls = (d+1+(extra if crash==2 else 0)) if path_failure else builds+extra
            assert int(calls)==expected_calls and observed==release,(case,view,a)
    return len(checks)


def check(sanitize,directional,set_range):
    with tempfile.TemporaryDirectory() as dest:
        tmp=Path(dest);cs=corpus();rs=tmp/'rust'
        entry='set_range_history' if set_range else 'directional_history' if directional else 'range_history'
        if directional:
            cs=[(*c[:6],mask,*c[7:]) for c in cs if c[5]&3!=3
                for mask in ((0,MASK) if c[5]&3==0 else ((0,) if c[5]&3==1 else (MASK,)))]
            cs=list(dict.fromkeys(cs))
        cfg = ['--cfg','set_range'] if set_range else []
        subprocess.run([os.getenv('RUSTC','rustc'),'--edition=2021','-O',*cfg,HERE/'range_oracle.rs','-o',rs],check=True)
        wants = [oracle(c,set_range) for c in cs]
        native = outputs(compile_range(tmp,sanitize,False,entry),[(*c,-1) for c in cs])
        rust = outputs(rs,cs)
        empty_invalid = 0
        calls = []
        faults = 0
        for i,(c,(kind,h),v,r) in enumerate(zip(cs,wants,native,rust,strict=True)):
            assert v==f'{int(kind=="ok")} {h}',(c,v,(kind,h))
            assert r==(f'ok {h}' if kind=='ok' else kind),(c,r,kind,h)
            if not keys(c[0],c[2]) and c[5]&3==3 and (c[3]>c[4] or (c[3]==c[4] and c[5]&12==12)):
                empty_invalid += 1
            if i%113==0:
                call = Call(entry, c, h if kind == 'ok' else None, fuel=2_000_000)
                if kind == 'fault':
                    ref = subprocess.run([NATIVE, 'reference', HERE/'bounds.vive', entry, *map(str, call.run_args())],
                                         text=True, capture_output=True)
                    assert ref.returncode and 'fault in procedure' in ref.stderr, (c, ref.stderr)
                    faults += 1
                else:
                    calls.append(call)
        check_calls(HERE / 'bounds.vive', calls, CORE)
        traces=trace_histories(tmp,sanitize,directional,entry,set_range)
        kind='BTreeSet' if set_range else 'BTreeMap'
        print(f'{len(cs)} complete range histories matched sorted keys and Rust {kind}, including {empty_invalid} '
              f'otherwise-invalid bounds on empty trees; {len(calls) + faults} Reference; {traces} resource, refusal and retry traces')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sanitize',action='store_true')
    family=p.add_mutually_exclusive_group()
    family.add_argument('--directional',action='store_true')
    family.add_argument('--set',action='store_true')
    args=p.parse_args();check(args.sanitize,args.directional,args.set)
