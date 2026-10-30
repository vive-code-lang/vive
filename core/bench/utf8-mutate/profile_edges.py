"""Measure one public literal pattern or owning split after constructing the inputs."""
from pathlib import Path
import json
import os
import re
import subprocess
import sys
from check import HERE,run

def cases():
    for op,name in enumerate(['starts','ends','strip-prefix','strip-suffix']):
        for row,n,m,h,p,difference in [
            ('empty',4096,0,0,0,0),('short',65536,8,3,1,0),('too-long',15,16,1,2,0),
            ('equal',65536,65536,0,0,0),('shifted',65536,65536,3,1,0),
            ('first-mismatch',65536,65536,3,1,1),('last-mismatch',65536,65536,3,1,2),
        ]:
            yield name+'-'+row,[n,m,h,p,op,difference,0]
    for cut in [0,1,7,8,32768,65535,65536]:
        yield f'split-{cut}',[65536,0,0,0,4,0,cut]

def profile(issuer,out):
    out.mkdir();source=HERE/'edge_regions.vive';cc=os.environ['CC']
    unit=out/'unit.c'
    unit.write_text(run([issuer/'.lake/build/bin/nativeC','export',source,'edge_region','vive_edges',
                         '--trust-foreign-module',source]).stdout)
    for obj,file in [('unit',unit),('meter',HERE.parent/'utf8-owned-bytes/meter.c')]:
        run([cc,'-O3','-march=x86-64-v3','-std=c11','-I',issuer/'runtime','-c',file,'-o',out/(obj+'.o')])
    run(['ar','rcs',out/'libedges.a',out/'unit.o',out/'meter.o'])
    exe=out/'run';rust=os.environ['RUSTC']
    run([rust,'--edition=2021','-C','opt-level=3','-C','target-cpu=x86-64-v3',HERE/'edge_regions.rs',
         '-L',out,'-l','static=edges','-o',exe])
    rows=[]
    for case,args in cases():
        row=dict(case=case,args=args);frames=set()
        for arm in ('vive','rust'):
            name=case+'-'+arm;trace=out/(name+'.callgrind')
            rec=subprocess.run(['valgrind','--tool=callgrind','--instr-atstart=no','--callgrind-out-file='+str(trace),
                                exe,arm,*map(str,args)],capture_output=True,text=True,check=True)
            (out/(name+'.stdout')).write_text(rec.stdout);(out/(name+'.stderr')).write_text(rec.stderr)
            row[arm]=int(re.search(r'^totals: (\d+)',trace.read_text(),re.M)[1]);frames.add(rec.stdout.strip())
        assert len(frames)==1,(case,frames)
        row['frame']=frames.pop();rows.append(row)
    q=dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).stdout.strip(),
           issuer=run(['git','-C',issuer,'rev-parse','HEAD']).stdout.strip(),rust=run([rust,'--version']).stdout.strip(),
           metric='Callgrind instructions for the selected operation and its result. Construction, result copying and destruction are outside the region.',rows=rows)
    (out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n');print(len(rows),q['source'])
if __name__=='__main__':
    profile(*map(Path,sys.argv[1:]))
