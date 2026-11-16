#!/usr/bin/env python3
"""Compare complete explicit/inferred source after identical Core emission."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import random
import statistics
import time

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT))
from surface.tools.native_frontend import request


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report',type=Path,required=True)
    parser.add_argument('--check-cost',action='store_true',help='also measure round-trip checking time on the resident native process')
    args=parser.parse_args()
    import tiktoken
    paths=['surface/tests/parameters/program.vive','surface/tests/inference/outcomes/program.vive']
    sources=[(ROOT/p).read_text() for p in paths]
    equal=[]
    for entry in ('combine','copy','nested','project','flip'):
        for strategy in ('inline','shared'):
            generated = [request('emit-core-export', path=str(ROOT/p), entry=entry, calls=strategy)['core'] for p in paths]
            assert generated[0] == generated[1]
            equal.append(dict(entry=entry,strategy=strategy))
    counts={}
    for name in ('cl100k_base','o200k_base'):
        encoding=tiktoken.get_encoding(name)
        a,b=[len(encoding.encode(s)) for s in sources]
        counts[name]=dict(explicit=a,inferred=b,ratio=round(b/a,6))
    report=dict(status='passed',git_base=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
        sources=dict(zip(('explicit','inferred'),paths)),tokenizer=f'tiktoken {tiktoken.__version__}',
        core_text_equal=equal,counts=counts,
        limits=['Complete source counts for one existing development program, not a held-out corpus.',
                'Both forms are Surface; this is not a direct-Core or whole-agent comparison.',
                'Emitted Core equality does not replace independent native behavior or prove general inference correctness.'])
    if args.check_cost:
        for path in paths:
            for _ in range(20): request('check', path=str(ROOT/path))
        rng=random.Random(230024);rows=[]
        for _ in range(7):
            order=[0,1];rng.shuffle(order);row={}
            for index in order:
                start=time.perf_counter_ns()
                for _ in range(200): request('check', path=str(ROOT/paths[index]))
                row[('explicit','inferred')[index]]=(time.perf_counter_ns()-start)/200
            rows.append(row)
        medians={key:statistics.median(row[key] for row in rows) for key in rows[0]}
        report['checking_wall']=dict(iterations_per_batch=200,batches=rows,median_ns=medians,
            inferred_explicit_ratio=medians['inferred']/medians['explicit'],
            scope='Resident frontend check wall time includes native module loading and one Python/JSON round trip per check. Excludes Core execution, native code generation and process startup.')
    args.report.parent.mkdir(parents=True,exist_ok=True)
    args.report.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(counts))


if __name__=='__main__':main()
