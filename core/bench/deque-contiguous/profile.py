"""Count the work between entering and leaving make_contiguous on each geometry."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'linked-extract'))
from replay import run


def profile(issuer, out):
    out.mkdir()
    cc, rust = os.environ['CC'], os.environ['RUSTC']
    src = HERE / 'measure.vive'
    unit = out / 'contiguous.c'
    unit.write_text(run([issuer/'.lake/build/bin/nativeC','export',src,'contiguous_words','vive_contiguous_words','--trust-foreign-module',src]))
    meter = HERE.parent/'typed-slice-loans/lexical/rotation_meter.c'
    for name, source in [('contiguous',unit), ('meter',meter)]:
        run([cc,'-O3','-march=x86-64-v3','-std=c11','-I',issuer/'runtime','-c',source,'-o',out/(name+'.o')])
    run(['ar','rcs',out/'libcontiguous.a',out/'contiguous.o',out/'meter.o'])
    client = out/'client'
    run([rust,'--edition=2021','-C','opt-level=3','-C','target-cpu=x86-64-v3',HERE/'measure.rs','-L',out,'-l','static=contiguous','-o',client])
    rows = []
    for cap in (256, 4096, 65536):
        shapes = [('contiguous',cap,0),('shift-low',3*cap//4,cap//8),('shift-high',3*cap//4,5*cap//8),
                  ('rotate-free',7*cap//8,5*cap//8),('rotate-zero',7*cap//8,3*cap//8),
                  ('full-half',cap,cap//2),('full-coprime',cap,cap//2-1)]
        for label,n,front in shapes:
            row = dict(label=label,cap=cap,n=n,front=front)
            digests = []
            for arm in ('vive','rust'):
                stem = f'{cap}-{label}-{arm}'
                raw = out/(stem+'.callgrind')
                job = subprocess.run(['valgrind','--tool=callgrind','--instr-atstart=no','--callgrind-out-file='+str(raw),
                                      client,arm,str(cap),str(n),str(front)],text=True,capture_output=True,check=True)
                (out/(stem+'.stdout')).write_text(job.stdout)
                (out/(stem+'.stderr')).write_text(job.stderr)
                digests.append(int(job.stdout))
                row[arm] = int(re.search(r'^totals: (\d+)',raw.read_text(),re.M)[1])
            assert digests[0] == digests[1],row
            row['digest'] = digests[0]
            rows.append(row)
            print(row,flush=True)
    report = dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),
                  rust=run([rust,'--version']).strip(),metric='Callgrind guest instructions for contiguous deque storage',rows=rows)
    (out/'qualification.json').write_text(json.dumps(report,indent=2)+'\n')


if __name__=='__main__':
    profile(*map(Path,sys.argv[1:]))
