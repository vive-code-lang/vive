"""Build, check and time complete ordered-map and ordered-set lifecycles."""
import argparse
from datetime import datetime, timezone
from functools import cache
import csv
import itertools
import json
import shutil
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path.insert(0, str(CORE))
from bench.algorithms.measure import MASK, SIZES, build, invoke, measure, run

KINDS = ('ordered_map','ordered_set')
CASES = tuple(itertools.product(KINDS, (0,1)))


@cache
def digest(kind, n, mode):
    # Addition modulo n gives the affine permutation independently of the
    # workload's multiply-and-mask implementation. Timed sizes are powers of two.
    def order(size):
        if not mode:
            return list(range(size))
        keys = []
        k = 109 % size if size else 0
        for _ in range(size):
            keys.append(k)
            k = (k + 2654435761) % size
        assert len(set(keys)) == size
        return keys

    h = 0
    def fold(*values):
        nonlocal h
        for x in values:
            h = (h*33+x) & MASK
    keys = order(n)
    data = {key:[i, i^90] for i,key in enumerate(keys)}
    for i,key in enumerate(keys[:n//2]):
        fold(key)
        if kind == 'ordered_map':
            fold(n+i, (n+i)^90)
    for i,key in enumerate(keys):
        fold(int((key + (i & 1)*n) in data))
    if kind == 'ordered_map':
        for start, length in [*((k,16) for k in keys[::127]), (0,n)]:
            for k in range(start, min(n, start+length)):
                value = data[k]
                fold(k, *value)
                value[1] ^= 7
    removed = [2*k for k in order(n//2)]
    remaining = sorted(set(keys).difference(removed))
    for key in [*removed, *remaining]:
        value = data.pop(key)
        fold(key)
        if kind == 'ordered_map':
            fold(*value)
    assert not data
    return h


def verify(out, bins):
    with (out/'allocations.tsv').open('w') as f:
        w = csv.writer(f, delimiter='\t', lineterminator='\n')
        w.writerow(('case','n','mode','app','allocations','frees','resizes','size16','digest'))
        for kind, mode in CASES:
            for n in (0,1,2,4,16,32,*SIZES):
                if n <= 32:
                    result = json.loads(run(bins/'nativeC','reference',HERE/f'{kind}.vive',f'{kind}_run',
                                            str(n),str(mode),'--fuel','5000000').stdout)
                    assert result == {'status':'ok','result':digest(kind,n,mode)}, (kind,n,mode,result)
                for app in ('vive','rust','cpp'):
                    invoke(out,kind,n,mode,app,oracle=digest)
                    if n not in SIZES:
                        continue
                    _,counts = invoke(out,kind,n,mode,app,audit=True,oracle=digest)
                    malloc,calloc,initial,frees,resizes,size16 = map(int,counts.split())
                    assert malloc+calloc+initial == frees, (kind,n,mode,app,counts)
                    if kind == 'ordered_map':
                        assert size16 == n+n//2, (kind,n,mode,app,counts)
                    w.writerow((kind,n,mode,app,frees,frees,resizes,size16,digest(kind,n,mode)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--cpu',type=int)
    parser.add_argument('--previous',type=Path,help='output directory of a completed ordered benchmark to run as a fourth arm')
    parser.add_argument('--source-revision', required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    bins = CORE/'.lake/build/bin'
    started = datetime.now(timezone.utc).isoformat()
    env = build(out,bins,HERE,KINDS)
    verify(out,bins)
    print('Reference, Vive, Rust, C++ and separate allocation audits agree.',flush=True)
    apps = ('vive','rust','cpp')
    if args.previous:
        previous = args.previous.resolve()
        env['previous_revision'] = json.loads((previous/'environment.json').read_text())['source_revision']
        for kind in KINDS:
            shutil.copy2(previous/f'{kind}-vive',out/f'{kind}-previous')
        apps += ('previous',)
    if args.cpu is not None:
        model = next(line.split(':',1)[1].strip() for line in
                     Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name'))
        env.update(cpu=args.cpu,cpu_model=model,blocks=24,repeats=4)
        measure(out,args.cpu,CASES,digest,repeats=4,apps=apps)
    env.update(source_revision=args.source_revision,run_start_utc=started,
               run_end_utc=datetime.now(timezone.utc).isoformat())
    (out/'environment.json').write_text(json.dumps(env,indent=2)+'\n')


if __name__ == '__main__':
    main()
