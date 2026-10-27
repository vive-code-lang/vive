from pathlib import Path
import json, os, subprocess, time
root = Path('/tmp/xatu-deque-iter')
core = Path('/tmp/xatu-double-ended/core')
base = [json.loads(x) for x in (root/'existing-exports.jsonl').read_text().splitlines()]
cases = [(x['unit'], x['proc'], 'vive_observe', x['stdout'].encode()) for x in base if x['arm'] == 'measured']
for name in ('ring_words', 'ring_owners'):
    cases.append((f'deque-iteration/{name}', f'{name}_run', f'vive_{name}', (root/'timing'/f'{name}.c').read_bytes()))
with (root/'integrated-exports.jsonl').open('x') as out:
    for unit, proc, symbol, expected in cases:
        argv=list(map(str,[core/'.lake/build/bin/nativeC','export',core/'bench'/(unit+'.vive'),proc,symbol]))
        start=time.time_ns()
        p=subprocess.Popen(argv,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        affinity=sorted(os.sched_getaffinity(p.pid))
        stdout,stderr=p.communicate()
        assert p.returncode == 0, (unit, stderr)
        equal=expected==stdout
        print(json.dumps(dict(unit=unit,proc=proc,symbol=symbol,args=argv,ns=start,end_ns=time.time_ns(),pid=p.pid,mask=affinity,status=p.returncode,equal=equal,original_size=len(expected),stdout=stdout.decode(),stderr=stderr.decode()),separators=(',',':')),file=out,flush=True)
        print(proc,len(expected),len(stdout),'equal' if equal else 'different',flush=True)
        if not equal:
            for name, product in [('before',expected), ('after',stdout)]:
                (root/f'integrated-{proc}-{name}.c').write_bytes(product)
