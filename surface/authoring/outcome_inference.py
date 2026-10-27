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
from surface.compiler.frontend import Checked, Emitter
from surface.compiler.shared import emit_shared


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report',type=Path,required=True)
    parser.add_argument('--check-cost',action='store_true',help='also measure warm in-process checking CPU')
    args=parser.parse_args()
    import tiktoken
    paths=['surface/tests/parameters/program.vive','surface/tests/inference/outcomes/program.vive']
    sources=[(ROOT/p).read_text() for p in paths];checked=list(map(Checked,sources))
    equal=[]
    for entry in ('combine','copy','nested','project','flip'):
        for strategy,emit in [('inline',lambda c,e:Emitter(c).program_export(e)),('shared',emit_shared)]:
            assert emit(checked[0],entry)[0]==emit(checked[1],entry)[0]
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
        for source in sources:
            for _ in range(20): Checked(source)
        rng=random.Random(230024);rows=[]
        for _ in range(7):
            order=[0,1];rng.shuffle(order);row={}
            for index in order:
                start=time.process_time_ns()
                for _ in range(200): Checked(sources[index])
                row[('explicit','inferred')[index]]=(time.process_time_ns()-start)/200
            rows.append(row)
        medians={key:statistics.median(row[key] for row in rows) for key in rows[0]}
        report['checking_cpu']=dict(iterations_per_batch=200,batches=rows,median_ns=medians,
            inferred_explicit_ratio=medians['inferred']/medians['explicit'],
            scope='Warm in-process checking CPU only. Excludes imports, I/O, Core admission, emission and native compilation; no production compile-time claim.')
    args.report.parent.mkdir(parents=True,exist_ok=True)
    args.report.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(counts))


if __name__=='__main__':main()
