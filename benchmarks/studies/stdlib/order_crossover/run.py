"""Price the shipped slice sort under alternative insertion cutoffs."""
import argparse
import ctypes
import json
import os
from pathlib import Path
import platform
import random
import shutil
import statistics
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[3] / 'core'
FIXTURE = CORE / 'bench/slice-bound-sort'
U64 = ctypes.c_uint64
MASK = (1 << 64) - 1


def mix(x):
    x = ((x ^ (x >> 30)) * 13787848793156543929) & MASK
    x = ((x ^ (x >> 27)) * 10723151780598845931) & MASK
    return x ^ (x >> 31)


def word_digest(n, shape, projected):
    def value(i):
        if shape == 0: return i
        if shape == 1: return n-i
        if shape == 2: return (i*11939 + 17) % 97
        if shape == 3: return mix(i)
        if i % 32 == 0 and i+1 < n: return i+1
        return i-1 if i % 32 == 1 else i
    key = (lambda x: mix(mix(mix(mix(x))))) if projected else None
    h = 7
    for x in sorted(map(value, range(n)), key=key, reverse=True):
        h = (h*33+x) & MASK
    return h


def external(name, symbol, args='count:word', outputs=''):
    return f'private foreign trusted nounwind proc {name} c {symbol} in {args} ok = {outputs} err =\n'


def tapped(source, marker, call):
    lines = []
    for i, line in enumerate(source.splitlines()):
        if line.startswith(marker):
            label = f'observed_{i}'
            lines.extend([f'  call {call} -> {label} {label}', label+':'])
        lines.append(line)
    return '\n'.join(lines)+'\n'


def fixture(directory, std, family, meter):
    resident = family == 'resident'
    source = (FIXTURE / ('owners.vive' if resident else 'probe.vive')).read_text()
    source = source.replace('../../std/', os.path.relpath(std, directory)+'/')
    if resident:
        source = source.replace('c sort_owner_phase ', 'c order_phase ')
        source = source.replace('private record ResidentOrder', external('observe_id', 'observe_resident',
                                'id:word rank:word')+'\nprivate record ResidentOrder')
        # Observe precisely the final drain, after the region and before releasing its payload.
        source = source.replace('  unpack item rank id payload\n  drop payload',
                                '  unpack item rank id payload\n  call observe_id id rank -> seen seen\nseen:\n  drop payload')
    else:
        source = source.replace('private record Ascending', external('phase','order_phase')+'\nprivate record Ascending')
        source = source.replace('  split.call sort_half<P> vec cut policy which else failed',
                                '  call phase 1 -> sorting sorting\nsorting:\n'
                                '  split.call sort_half<P> vec cut policy which else failed\n'
                                '  call phase 2 -> drained drained\ndrained:')
    if family == 'projected-word':
        source = source.replace('private record Ascending',external('projected','order_projected',
                                'a:word b:word code?:word','code')+'\nprivate record Ascending')
        source = source.replace('  call order_refs<word> left right order ?',
                                '  locals a:word b:word code:word\n  ref.word a left\n  ref.word b right\n'
                                '  call projected a b code ?\n  eq code 0 -> less other\nless:\n'
                                '  call order_less order ?\n  return ok\nother:\n  eq code 1 -> equal greater\nequal:\n'
                                '  call order_equal order ?\n  return ok\ngreater:\n  call order_greater order ?')
    if meter:
        marker = {'resident':'  ref.field flags policy forbidden', 'projected-word':'  ref.word a left',
                  'word':'  call order_refs<word> left right order'}[family]
        source = tapped(source, marker, 'count_compare 1')
        source = source.replace('private record ', external('count_compare','observe_compare')+'\nprivate record ',1)
    path = directory / 'sort.vive'
    path.write_text(source)
    return path


def build(issuer, root, scale, family, meter):
    directory = root / f'{1<<scale}-{family}-{"counts" if meter else "time"}'
    directory.mkdir()
    std = directory/'std'
    shutil.copytree(CORE/'std', std)
    policy = std/'order_policy.vive'
    policy.write_text(policy.read_text().replace('set scale 4',f'set scale {scale}'))
    algorithm = std/'slice_unstable_by.vive'
    if meter:
        source = tapped(algorithm.read_text(), '  slice.swap ', 'count_swap 1')
        source = tapped(source, '  slice.reverse child', 'count_reverse n')
        declarations = external('count_swap','observe_swap')+external('count_reverse','observe_reverse')
        algorithm.write_text(source.replace('private proc ', declarations+'\nprivate proc ',1))
    source = fixture(directory,std,family,meter)
    native = directory/'sort.c'
    entry = 'sort_residents' if family == 'resident' else 'words_ascending'
    cmd = [issuer/'.lake/build/bin/nativeC','export',source,entry,'vive_order_entry','--trust-foreign-module',source]
    if meter: cmd.extend(['--trust-foreign-module',algorithm])
    with native.open('w') as stream: subprocess.run(cmd,stdout=stream,check=True)
    lib = directory/('sort.dylib' if platform.system()=='Darwin' else 'sort.so')
    flags = ['-DRESIDENT'] if family == 'resident' else []
    subprocess.run([os.environ.get('CC','clang'),'-shared','-O3','-fPIC','-I',issuer/'runtime',
                    *flags,native,HERE/'host.c','-o',lib],check=True)
    fn = ctypes.CDLL(str(lib)).order_sample
    fn.argtypes = [U64,U64,U64,ctypes.POINTER(U64)]
    fn.restype = None
    return fn


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    parser.add_argument('--core',type=Path,default=CORE)
    parser.add_argument('--blocks',type=int,default=9)
    parser.add_argument('--cpu',type=int)
    args = parser.parse_args()
    if args.cpu is not None: os.sched_setaffinity(0,{args.cpu})
    out = args.output.resolve()
    out.mkdir()
    rows = []
    rng = random.Random(20261103)
    for family in ('word','projected-word','resident'):
        arms = {(1<<s,m):build(args.core,out,s,family,m) for s in (3,4,5) for m in (False,True)}
        for n in (12,17,32,63,128,511):
            for shape in range(5):
                expected = None if family=='resident' else word_digest(n,shape,family=='projected-word')
                counts = {}
                samples = {k:[] for k in (8,16,32)}
                def run(arm, reps):
                    buf = (U64*4)()
                    arms[arm](n,shape,reps,buf)
                    if expected is not None and buf[0]!=expected: raise ValueError((family,n,shape,arm,buf[0],expected))
                    return list(buf)
                for k in samples: counts[k] = run((k,True),1)[2:]
                reps = max(4,min(4096,250_000//max(1,run((16,False),8)[1]//8)))
                for _ in range(args.blocks):
                    for k in rng.sample(list(samples),len(samples)): samples[k].append(run((k,False),reps)[1]/reps)
                rows.append(dict(family=family,n=n,shape=shape,comparisons_swaps=counts,ns=samples,
                                 median_ns={k:statistics.median(v) for k,v in samples.items()}))
        print(f'{family}: {len(rows)} region clocks',flush=True)
        (out/'results.json').write_text(json.dumps(rows)+'\n')


if __name__=='__main__':
    main()
