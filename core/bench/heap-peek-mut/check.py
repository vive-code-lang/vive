"""Compare editable heap roots with Rust, an independent sorted model and allocation custody."""
import argparse
from importlib import import_module
from itertools import product
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path.insert(0,str(CORE))
probe = import_module("bench.deque-gap.check")


def expected(n,steps,mode,seed,deny):
    jobs = {}
    calls = int(n != 0)
    if n and deny == 0:
        return False,0,calls,[]
    events = []
    h = 7

    def mix(x):
        nonlocal h
        h = (h*33+x) & probe.MASK

    def observe(id):
        for x in (jobs[id],id,id,id^90):
            mix(x)

    def release(id):
        events.append((id+int(n!=0),16,id))
        del jobs[id]

    for id in range(n):
        at = calls
        calls += 1
        if at == deny:
            h = 37
            break
        jobs[id] = ((id*13)^seed)&15
    else:
        for i in range(steps):
            if not jobs:
                mix(225)
                break
            id = max(jobs,key=lambda k:(jobs[k],k))
            observe(id)
            if mode == 1 or mode == 3 and i%2 == 0:
                jobs[id] = i&3
            elif mode == 2:
                jobs[id] = (jobs[id]+17+i)&probe.MASK
            elif mode in (3,4):
                release(id)
    mix(len(jobs))
    for id in sorted(jobs,key=lambda k:(jobs[k],k),reverse=True):
        observe(id)
        release(id)
    return True,h,calls,events


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sanitize',action='store_true')
    args=p.parse_args()
    ordinary=list(product((0,1,2,3,7,16,31),(0,1,3,9,37),range(5),(0,7,probe.MASK)))
    failures=[(*case,deny) for case in ordinary if case[1] in (3,37) and case[3]==7
              for deny in range(case[0]+3)]
    with tempfile.TemporaryDirectory() as tmp:
        out=Path(tmp)
        sp.run([os.getenv('RUSTC','rustc'),'--edition=2021','-O',HERE/'stock.rs','-o',out/'stock'],check=True)
        raw=''.join(' '.join(map(str,c))+'\n' for c in ordinary)
        stock=sp.check_output([out/'stock'],input=raw,text=True).splitlines()
        assert [int(x) for x in stock]==[expected(*c,-1)[1] for c in ordinary]
        counts,refs=probe.check(HERE/'jobs.vive','heap_edit_run',[(*case,-1) for case in ordinary]+failures,
                                expected,args.sanitize,out)
        source=os.path.relpath(CORE/'std/binary_heap.vive',out)
        for name,body,why in (
            ('drop','proc bad in edit:HeapPeekMut<word> ok - err -\n  drop edit\n  return ok\nend','no implicit disposer'),
            ('drop_open','proc bad in edit:HeapRootEdit<word> ok - err -\n  drop edit\n  return ok\nend','no implicit disposer'),
            ('drop_view','proc bad in guard:HeapPeekMut<word> ok - err -\n  locals v:ref<HeapPeekMut<word>> item:ref<word> edit:HeapRootEdit<word> x:word\n  ref.local v guard\n  call heap_peek_mut_get<word> v item else empty\n  drop v\n  call heap_peek_mut_edit<word> guard edit x else lost\n  fault\nlost:\n  fault\nempty:\n  fault\nend','live read span or reference'),
            ('edit_held','proc bad in guard:HeapPeekMut<word> ok - err -\n  locals v:ref<HeapPeekMut<word>> item:ref<word> edit:HeapRootEdit<word> x:word\n  ref.local v guard\n  call heap_peek_mut_get<word> v item else empty\n  call heap_peek_mut_edit<word> guard edit x else lost\n  fault\nlost:\n  fault\nempty:\n  fault\nend','live read span or reference'),
            ('alias','proc bad in heap:BinaryHeap<word> ok - err -\n  locals v:ref<BinaryHeap<word>> edit:HeapPeekMut<word>\n  ref.local v heap\n  call heap_peek_mut<word> heap edit else lost\n  fault\nlost:\n  fault\nend','live read span or reference')):
            case=out/(name+'.vive')
            case.write_text(f'import {source}\n'+body+'\n')
            run=sp.run([probe.BINS/'vive','check',case],capture_output=True,text=True)
            assert run.returncode and why in run.stdout+run.stderr,(name,run.stdout,run.stderr)
    print(f'{len(ordinary)} Rust/sorted/native edit histories, {counts-len(ordinary)} allocation controls, {refs} Reference and five checker refusals')


if __name__=='__main__':
    main()
