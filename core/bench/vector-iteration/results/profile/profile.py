from pathlib import Path
import json, os, subprocess, sys, time
from importlib import import_module
root=Path('/tmp/xatu-vec-iter')
sys.path.insert(0,str(root/'core'))
oracle=import_module('bench.vector-iteration.measure').digest
out=root/'back-profile'
out.mkdir()
with (out/'dispatch.jsonl').open('x') as f:
 for arm in ('vive','rust','cpp'):
    executable=root/'timing'/('iter_words-'+arm)
    fun=('vive_' if arm=='vive' else 'run_')+'iter_words'
    for mode in (0,1,2):
        profile=out/f'{arm}-{mode}.callgrind'
        args=['valgrind','--tool=callgrind','--collect-atstart=no','--toggle-collect='+fun,'--cache-sim=no','--branch-sim=no','--callgrind-out-file='+str(profile),str(executable),'65536',str(mode),'1']
        s=time.time_ns();p=subprocess.Popen(args,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
        mask=sorted(os.sched_getaffinity(p.pid));o,e=p.communicate()
        print(json.dumps(dict(args=args,start_ns=s,end_ns=time.time_ns(),pid=p.pid,mask=mask,status=p.returncode,stdout=o,stderr=e),separators=(',',':')),file=f,flush=True)
        assert p.returncode==0 and int(o.split()[0])==oracle('iter_words',65536,mode)
        print(arm,mode,next(x for x in profile.read_text().splitlines() if x.startswith('summary:')),flush=True)
