"""Count instructions while both programs traverse and reverse the same mutable chunks."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/'linked-extract'))
from replay import run

def profile(core,out):
    out.mkdir()
    cc,rust=os.environ['CC'],os.environ['RUSTC']
    workload=HERE/'measure.vive'
    unit=out/'chunks.c'
    unit.write_text(run([core/'.lake/build/bin/nativeC','export',workload,'chunk_words','vive_chunk_words',
                         '--trust-foreign-module',workload]))
    marker=HERE.parents[1]/'typed-slice-loans/lexical/rotation_meter.c'
    for name,source in [('chunks',unit),('meter',marker)]:
        run([cc,'-O3','-march=x86-64-v3','-std=c11','-I',core/'runtime','-c',source,'-o',out/(name+'.o')])
    run(['ar','rcs',out/'libchunks.a',out/'chunks.o',out/'meter.o'])
    exe=out/'client'
    run([rust,'--edition=2021','-C','opt-level=3','-C','target-cpu=x86-64-v3',HERE/'measure.rs',
         '-L',out,'-l','static=chunks','-o',exe])
    rows=[]
    walks=[(1,0,0),(8,0,0),(8,0,1),(8,1,1),(127,2,0),(127,3,1),(1024,2,1)]
    ends=[(8,kind,0) for kind in range(4,8)] + [(0,4,0),(0,7,0),(1024,4,0),(1024,6,0)]
    indexed=[(width,kind,0) for width in (8,127) for kind in range(8,12)]
    for n in (4096,65536):
        for width,kind,alternate in walks+ends+indexed:
            case=(n,width,kind,alternate);row=dict(zip(('n','width','kind','alternate'),case,strict=True))
            digests=[]
            for arm in ('vive','rust'):
                stem='-'.join(map(str,case))+'-'+arm
                raw=out/(stem+'.callgrind')
                p=subprocess.run(['valgrind','--tool=callgrind','--instr-atstart=no','--callgrind-out-file='+str(raw),
                                  exe,arm,*map(str,case)],text=True,capture_output=True,check=True)
                (out/(stem+'.stdout')).write_text(p.stdout);(out/(stem+'.stderr')).write_text(p.stderr)
                row[arm]=int(re.search(r'^totals: (\d+)',raw.read_text(),re.M)[1]);digests.append(int(p.stdout))
            assert digests[0]==digests[1],(row,digests)
            row['digest']=digests[0];rows.append(row);print(row,flush=True)
    record=dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).strip(),rust=run([rust,'--version']).strip(),
                metric='Callgrind guest instructions inside chunk walks, endpoint visits and indexed row/remainder operations',rows=rows)
    (out/'qualification.json').write_text(json.dumps(record,indent=2)+'\n')

if __name__=='__main__':
    profile(*map(Path,sys.argv[1:]))
