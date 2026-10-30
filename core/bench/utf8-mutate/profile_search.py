"""Compare marked literal search operations in Vive, Clang C++ and Rust 1.88."""
from pathlib import Path
import json
import os
import re
import subprocess
import sys

from check import HERE, run


def cases():
    variants=[
        ('empty',4096,0,3,1),('early',65536,32,0,0),('late',65536,32,3,1),('absent',65536,32,5,2),
        ('late',65536,1,7,4),('absent',65536,1,1,6),('late',65536,127,3,1),
        ('periodic-miss',8192,127,0,0),('periodic-miss',16384,127,3,1),
        ('periodic-interior-miss',16384,127,4,1),('periodic-both-present',16384,127,1,5),
        ('periodic-hit',65536,127,3,1),('overlap',65536,129,3,1),('unicode-late',65536,9,5,2),
    ]
    for op,method in enumerate(('find','rfind','contains','split-once','rsplit-once')):
        for kind,n,m,h,p in variants:
            yield f'{method}-{kind}-{n}-{m}',[kind,n,m,h,p,op]


def profile(issuer,out):
    out.mkdir()
    cc=os.environ['CC'];cpp=os.environ.get('CXX','clang++-18');rust=os.environ['RUSTC']
    source=HERE/'search_region.vive';unit=out/'unit.c'
    unit.write_text(run([issuer/'.lake/build/bin/nativeC','export',source,'search_region','vive_search',
                         '--trust-foreign-module',source]).stdout)
    for name,file in [('unit',unit),('meter',HERE.parent/'utf8-owned-bytes/meter.c')]:
        run([cc,'-O3','-march=x86-64-v3','-std=c11','-I',issuer/'runtime','-c',file,'-o',out/(name+'.o')])
    run([cpp,'-std=c++20','-stdlib=libstdc++','-O3','-march=x86-64-v3','-c',HERE/'search_cpp.cc','-o',out/'cpp.o'])
    run(['ar','rcs',out/'libsearch.a',out/'unit.o',out/'meter.o',out/'cpp.o'])
    exe=out/'run'
    run([rust,'--edition=2021','-C','opt-level=3','-C','target-cpu=x86-64-v3',HERE/'search_regions.rs',
         '-L',out,'-l','static=search','-l','stdc++','-o',exe])
    rows=[]
    for case,args in cases():
        row=dict(case=case,args=args);images=set()
        for arm in ('vive','cpp','rust'):
            name=case+'-'+arm;trace=out/(name+'.callgrind')
            job=subprocess.run(['valgrind','--tool=callgrind','--instr-atstart=no','--callgrind-out-file='+str(trace),
                                exe,arm,*map(str,args)],capture_output=True,text=True,check=True)
            (out/(name+'.stdout')).write_text(job.stdout);(out/(name+'.stderr')).write_text(job.stderr)
            row[arm]=int(re.search(r'^totals: (\d+)',trace.read_text(),re.M)[1])
            images.add(job.stdout.strip())
        assert len(images)==1,(case,images)
        row['frame']=images.pop();rows.append(row)
        with (out/'cells.jsonl').open('a') as f: print(json.dumps(row),file=f)
    meta=dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).stdout.strip(),
              issuer=run(['git','-C',issuer,'rev-parse','HEAD']).stdout.strip(),
              clang=run([cpp,'--version']).stdout.splitlines()[0],rust=run([rust,'--version']).stdout.strip(),
              metric='Guest instructions for the selected operation and its scalar result. Construction, independent full split-byte verification and destruction are outside the marker.',rows=rows)
    (out/'qualification.json').write_text(json.dumps(meta,indent=2)+'\n');print(len(rows),meta['source'])

if __name__=='__main__':
    profile(*map(Path,sys.argv[1:]))
