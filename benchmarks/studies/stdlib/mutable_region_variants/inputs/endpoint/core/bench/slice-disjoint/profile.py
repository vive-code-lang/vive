"""Count guest instructions for granting both ranges and reversing them in place."""
from pathlib import Path
import json
import os
import re
import subprocess
import sys
from check import MAX, run

HERE=Path(__file__).resolve().parent

def profile(issuer,out):
    out.mkdir()
    cc,rust=os.environ['CC'],os.environ['RUSTC']
    source=HERE/'measure.vive'
    code=out/'pair.c'
    code.write_text(run([issuer/'.lake/build/bin/nativeC','export',source,'measure_pair','vive_measure_pair','--trust-foreign-module',source]))
    marker=HERE.parent/'typed-slice-loans/lexical/rotation_meter.c'
    for name,file in [('pair',code),('meter',marker)]:
        run([cc,'-O3','-march=x86-64-v3','-std=c11','-I',issuer/'runtime','-c',file,'-o',out/(name+'.o')])
    run(['ar','rcs',out/'libpair.a',out/'pair.o',out/'meter.o'])
    exe=out/'runner'
    run([rust,'--edition=2021','-C','opt-level=3','-C','target-cpu=x86-64-v3',HERE/'measure.rs','-L',out,'-l','static=pair','-o',exe])
    rows=[]
    cases=[]
    for n in (4096,65536):
        pairs=[('gapped-eight',2,10,16,24),('reversed-eight',16,24,2,10),('large',0,n//4,n//2,3*n//4),
               ('adjacent-empty',0,8,8,8),('inside-empty',0,8,4,4),('out-of-bounds',0,8,MAX,MAX)]
        cases.extend((n,label,a,b,c,d,nested) for label,a,b,c,d in pairs for nested in (0,1))
    for n in (0,1,17,4096,65536):
        cases.extend((n,label,0,0,0,0,mode) for label,mode in [('first',2),('last',3)])
    for n,label,a,b,c,d,nested in cases:
        args=[n,a,b,c,d,nested]
        row=dict(n=n,case=label,nested=nested,ranges=[a,b,c,d])
        results=[]
        for arm in ('vive','rust'):
            stem=f'{n}-{label}-{nested}-{arm}'
            raw=out/(stem+'.callgrind')
            job=subprocess.run(['valgrind','--tool=callgrind','--instr-atstart=no','--callgrind-out-file='+str(raw),exe,arm,*map(str,args)],check=True,text=True,capture_output=True)
            (out/(stem+'.stdout')).write_text(job.stdout)
            (out/(stem+'.stderr')).write_text(job.stderr)
            results.append(int(job.stdout))
            row[arm]=int(re.search(r'^totals: (\d+)',raw.read_text(),re.M)[1])
        assert results[0]==results[1],(row,results)
        row['digest']=results[0]
        rows.append(row)
    report=dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).strip(),rust=run([rust,'--version']).strip(),metric='Callgrind guest instructions for one checked pair and both reversals, outside setup and final full digest',rows=rows)
    (out/'qualification.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))

if __name__=='__main__':
    profile(*map(Path,sys.argv[1:]))
