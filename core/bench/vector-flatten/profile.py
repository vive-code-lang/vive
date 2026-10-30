"""Measure the flatten conversion after constructing real typed rows."""
from itertools import product
from pathlib import Path
import os,json,re,subprocess,sys
from check import run,HERE

def profile(issuer,out):
    out.mkdir()
    cc,rust=os.environ['CC'],os.environ['RUSTC']
    src=HERE/'measure.vive'
    unit=out/'flatten.c'
    unit.write_text(run([issuer/'.lake/build/bin/nativeC','export',src,'measure_flatten','vive_measure_flatten','--trust-foreign-module',src]))
    marker=HERE.parent/'typed-slice-loans/lexical/rotation_meter.c'
    for name,source in [('flatten',unit),('meter',marker)]:
        run([cc,'-O3','-march=x86-64-v3','-std=c11','-I',issuer/'runtime','-c',source,'-o',out/(name+'.o')])
    run(['ar','rcs',out/'libflat.a',out/'flatten.o',out/'meter.o'])
    exe=out/'runner'
    run([rust,'--edition=2021','-C','opt-level=3','-C','target-cpu=x86-64-v3',HERE/'measure.rs','-L',out,'-l','static=flat','-o',exe])
    rows=[]
    for width,count in product((0,1,3,8),(0,16,4096,65536)):
        row=dict(width=width,count=count)
        digests=[]
        for arm in ('vive','rust'):
            name=f'{width}-{count}-{arm}'
            raw=out/(name+'.callgrind')
            p=subprocess.run(['valgrind','--tool=callgrind','--instr-atstart=no','--callgrind-out-file='+str(raw),exe,arm,str(width),str(count)],check=True,text=True,capture_output=True)
            (out/(name+'.stdout')).write_text(p.stdout);(out/(name+'.stderr')).write_text(p.stderr)
            row[arm]=int(re.search(r'^totals: (\d+)',raw.read_text(),re.M)[1])
            digests.append(int(p.stdout))
        assert digests[0]==digests[1],(row,digests)
        row['digest']=digests[0]
        rows.append(row)
    receipt=dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),rust=run([rust,'--version']).strip(),metric='Callgrind guest instructions for consuming typed rows and reading flat length/capacity; excludes row construction and destruction',rows=rows)
    (out/'qualification.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt))
if __name__=='__main__':
    profile(*map(Path,sys.argv[1:]))
