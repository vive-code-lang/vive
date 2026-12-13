"""Compare consuming LinkedList with Rust and the same Vive list consumed by raw pops."""
import argparse
from importlib import import_module
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path.insert(0,str(CORE))
scenarios = import_module('bench.deque-iteration.check')


def sources(tmp):
    source = (scenarios.HERE/'trace.vive').read_text()
    source = source.replace('std.deque_storage', 'std.linked_list')
    source = source.replace('DequeIntoIter','ListIntoIter').replace('Deque','LinkedList').replace('deque_','list_')
    # Recover the linked list's exact remaining length at the same observation point.
    source = source.replace('list_capacity_ref','list_len')
    typed, raw = tmp/'typed.vive', tmp/'raw.vive'
    typed.write_text(source)
    source = '\n'.join(row for row in source.splitlines() if not row.startswith("import std.list_into_iter"))
    for a,b in [('ListIntoIter<','LinkedList<'),('list_into_next_back<','list_pop_back<'),
                ('list_into_next<','list_pop_front<'),('list_into_len<','list_len<'),
                ('list_into_release_empty<','list_release_empty<'),('list_into_iter<','raw_start<'),
                ('list_into_remaining<','raw_recover<')]:
        source=source.replace(a,b)
    for name,err in [('raw_start','src'),('raw_recover','dst')]:
        source += f'\nproc {name}<T> in src:LinkedList<T> dst?:LinkedList<T> ok dst err {err}\n  move src dst\n  return ok\nend\n'
    raw.write_text(source)
    return typed, raw


def build(source, proc, tmp, flags):
    unit = tmp/'unit.c'
    unit.write_bytes(subprocess.check_output([CORE/'.lake/build/bin/nativeC','export',source,proc,'vive_probe']))
    exe = tmp/(source.stem+'-'+proc)
    subprocess.run([os.getenv('CC','cc'),'-std=c11','-O2',*flags,'-I',CORE/'runtime','-I',tmp,
                    CORE/'bench/deque-gap/audit.c','-o',exe],check=True)
    return exe


def outputs(cmd, rows):
    data=''.join(' '.join(map(str,row))+'\n' for row in rows)
    return subprocess.check_output(cmd,input=data,text=True).splitlines()


def rejected(tmp):
    prefix='import std.list_into_iter (ListIntoIter, list_into_iter), std.linked_list (LinkedList, list_len)\n'
    cases = [
        ("pending", """resource P data:owner
proc bad in iter:ListIntoIter<P> ok - err -
  drop iter
  return ok
end
""", "no implicit disposer"),
        ("borrow", """proc bad in q:LinkedList<word> ok = err =
  locals n:word view:ref<LinkedList<word>> iter:ListIntoIter<word>
  ref.local view q
  call list_into_iter<word> q iter ?
  call list_len<word> view n ?
  fault
end
""", "live read span or reference"),
    ]
    for name,source,diagnostic in cases:
        file=tmp/(name+'.vive');file.write_text(prefix+source)
        r=subprocess.run([CORE/'.lake/build/bin/nativeC','export',file,'bad','vive_unused'],capture_output=True,text=True)
        assert r.returncode==1 and diagnostic in r.stderr,(name,r.stderr)
    print('2 illegal consuming iterator uses rejected',flush=True)


def check(tmp, typed, raw, proc, flags, oracle):
    clients=[build(src,proc,tmp,flags) for src in (typed,raw)]
    disposable=proc=='dispose_trace'
    cases=list(dict.fromkeys(scenarios.cases(disposable)))
    for n in (0,1,5,13):
        for mode in range(2 if disposable else 6):
            case=(n,n+1,n | (0xAAAA<<5),mode)
            attempts=int(outputs([clients[0]],[(*case,-1)])[0].split()[2])
            cases.extend((*case,deny) for deny in range(attempts+1))
    cases=list(dict.fromkeys(cases))
    got, baseline=[outputs([exe],cases) for exe in clients]
    success=list(dict.fromkeys(case[:4] for case in cases))
    rust=dict(zip(success,map(int,outputs([oracle,proc],success)),strict=True))
    refs=0
    for i,(args,observed,expected) in enumerate(zip(cases,got,baseline,strict=True)):
        assert observed==expected,(proc,args,observed,expected)
        ok,h,attempts,*events=observed.split()
        ids=[int(event.split(',')[0]) for event in events]
        assert len(ids)==len(set(ids)) and all(id<int(attempts) for id in ids)
        if ok=='1': assert int(h)==rust[args[:4]],(proc,args,h,rust[args[:4]])
        if i % max(1,len(cases)//50)==0:
            deny=['--deny-allocation',str(args[-1])] if args[-1]>=0 else []
            result=json.loads(subprocess.check_output([CORE/'.lake/build/bin/nativeC','reference',typed,proc,
                                                      *map(str,args[:4]),*deny]))
            assert result=={'status':'ok' if ok=='1' else 'err','result':int(h) if ok=='1' else None},(args,result,h)
            refs+=1
    print(f'{proc}: {len(cases)} allocation and disposal histories, {len(success)} Rust LinkedList controls, {refs} Reference cases',flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sanitize',action='store_true')
    args=parser.parse_args()
    flags=['-fsanitize=address,undefined','-fno-sanitize-recover=all'] if args.sanitize else []
    with tempfile.TemporaryDirectory() as dirname:
        tmp=Path(dirname);typed,raw=sources(tmp);oracle=tmp/'rust'
        subprocess.run([os.getenv('RUSTC','rustc'),'--edition=2021','-O',HERE/'into_oracle.rs','-o',oracle],check=True)
        rejected(tmp)
        for proc in ('list_trace','dispose_trace'):
            check(tmp,typed,raw,proc,flags,oracle)
