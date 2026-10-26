"""Shared correctness, allocation and timing driver for owning container workloads."""
import argparse
import csv
from datetime import datetime, timezone
import itertools
import json
from pathlib import Path
import shutil

from bench.algorithms.measure import SIZES, build, invoke, measure, run


def verify(out, bins, here, cases, oracle, payload_count, apps=('vive','rust','cpp')):
    with (out/'allocations.tsv').open('w') as f:
        w = csv.writer(f, delimiter='\t', lineterminator='\n')
        w.writerow(('case','n','mode','app','allocations','frees','resizes','size16','digest'))
        for kind, mode in cases:
            for n in (0,1,2,4,16,32,*SIZES):
                if n <= 32:
                    result = json.loads(run(bins/'nativeC','reference',here/f'{kind}.vive',f'{kind}_run',
                                            str(n),str(mode),'--fuel','5000000').stdout)
                    assert result == {'status':'ok','result':oracle(kind,n,mode)}, (kind,n,mode,result)
                for app in apps:
                    invoke(out,kind,n,mode,app,oracle=oracle)
                    if n not in SIZES:
                        continue
                    _,counts = invoke(out,kind,n,mode,app,audit=True,oracle=oracle)
                    malloc,calloc,initial,frees,resizes,size16 = map(int,counts.split())
                    assert malloc+calloc+initial == frees, (kind,n,mode,app,counts)
                    expected = payload_count(kind,n)
                    if expected is not None:
                        assert size16 == expected, (kind,n,mode,app,counts)
                    w.writerow((kind,n,mode,app,frees,frees,resizes,size16,oracle(kind,n,mode)))


def run_lifecycles(doc, here, kinds, oracle, payload_count, modes=(0,1)):
    cases = tuple(itertools.product(kinds,modes))
    parser = argparse.ArgumentParser(description=doc)
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--cpu',type=int)
    parser.add_argument('--previous',type=Path,help='output directory of a previous benchmark to run as a fourth arm')
    parser.add_argument('--source-revision', required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    bins = here.parents[1]/'.lake/build/bin'
    started = datetime.now(timezone.utc).isoformat()
    env = build(out,bins,here,kinds)
    verify(out,bins,here,cases,oracle,payload_count)
    print('Reference, Vive, Rust, C++ and separate allocation audits agree.',flush=True)
    apps = ('vive','rust','cpp')
    if args.previous:
        previous = args.previous.resolve()
        env['previous_revision'] = json.loads((previous/'environment.json').read_text())['source_revision']
        for kind in kinds:
            shutil.copy2(previous/f'{kind}-vive',out/f'{kind}-previous')
        apps += ('previous',)
    if args.cpu is not None:
        model = next(line.split(':',1)[1].strip() for line in
                     Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name'))
        env.update(cpu=args.cpu,cpu_model=model,blocks=24,repeats=4)
        measure(out,args.cpu,cases,oracle,repeats=4,apps=apps)
    env.update(source_revision=args.source_revision,run_start_utc=started,
               run_end_utc=datetime.now(timezone.utc).isoformat())
    (out/'environment.json').write_text(json.dumps(env,indent=2)+'\n')
