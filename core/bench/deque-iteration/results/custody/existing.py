from pathlib import Path
import json,os,subprocess,time
root=Path('/tmp/xatu-deque-iter')
compiler=root/'core/.lake/build/bin/nativeC'
cases=[('deque-gap/wrap_words','wrap_words_run'),('deque-gap/wrap_owners','wrap_owners_run'),
       ('deque-gap/pending','ring_trace'),('deque-gap/pending','ring_reads'),('deque-gap/pending','ring_rotate'),
       ('owned-collections/deque','deque_run'),('deque-rotate/rotate_words','rotate_words_run'),
       ('deque-rotate/rotate_owners','rotate_owners_run')]
with (root/'existing-exports.jsonl').open('x') as f:
 for unit,proc in cases:
    outputs=[]
    for name,path in [('parent',root/'comparison-old/core'),('measured',root/'core')]:
        args=list(map(str,[compiler,'export',path/'bench'/(unit+'.vive'),proc,'vive_observe']))
        s=time.time_ns();p=subprocess.Popen(args,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
        mask=sorted(os.sched_getaffinity(p.pid));o,e=p.communicate()
        print(json.dumps(dict(unit=unit,proc=proc,arm=name,args=args,ns=s,end_ns=time.time_ns(),pid=p.pid,mask=mask,status=p.returncode,stdout=o,stderr=e),separators=(',',':')),file=f,flush=True)
        assert not p.returncode and not e,(args,e)
        outputs.append(o)
    assert outputs[0]==outputs[1],proc
    print(proc,len(outputs[0]),'equal')
