"""Count the instructions from opening the checked mutable range to closing it."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def run(args):
    return subprocess.check_output(args,text=True)


def profile(issuer, out):
    out.mkdir()
    cc, rust = os.environ['CC'], os.environ['RUSTC']
    version = run([rust,'--version']).strip()
    assert version.startswith('rustc 1.88.0 ')
    src = HERE/'measure.vive'
    unit = out/'walk.c'
    unit.write_text(run([issuer/'.lake/build/bin/nativeC','export',src,'walk_words','vive_deque_walk','--trust-foreign-module',src]))
    for name,source in [('walk',unit),('marker',HERE/'marker.c')]:
        run([cc,'-O3','-march=x86-64-v3','-std=c11','-I',issuer/'runtime','-c',source,'-o',out/(name+'.o')])
    run(['ar','rcs',out/'libwalk.a',out/'walk.o',out/'marker.o'])
    client=out/'client'
    run([rust,'--edition=2024','-O','-Ctarget-cpu=x86-64-v3','-Clinker='+cc,HERE/'measure.rs',
         '-L','native='+str(out),'-l','static=walk','-o',client])
    rows=[]
    for n in (4096,65536):
        for wrapped,interior,dir in [(0,0,0),(0,0,1),(0,0,2),(1,0,0),(1,1,1),(1,1,2)]:
            fields=(n,wrapped,interior,dir)
            row=dict(n=n,wrapped=wrapped,interior=interior,direction=dir)
            digests=[]
            for arm in ('vive','rust'):
                stem='-'.join(map(str,fields))+'-'+arm; raw=out/(stem+'.callgrind')
                job=subprocess.run(['valgrind','--tool=callgrind','--instr-atstart=no','--callgrind-out-file='+str(raw),client,arm,*map(str,fields)],text=True,capture_output=True,check=True)
                (out/(stem+'.stdout')).write_text(job.stdout);(out/(stem+'.stderr')).write_text(job.stderr)
                digests.append(int(job.stdout));row[arm]=int(re.search(r'^totals: (\d+)',raw.read_text(),re.M)[1])
            assert digests[0]==digests[1],fields
            row['digest']=digests[0];rows.append(row);print(row,flush=True)
    facts=dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),rust=version,
               metric='Callgrind instructions inside cursor open, visit, edit and close',rows=rows)
    (out/'qualification.json').write_text(json.dumps(facts,indent=2)+'\n')


if __name__=='__main__':
    profile(*map(Path,sys.argv[1:]))
