"""Check mixed-end drain, ownership transfer, recovery and reuse against Rust."""
import argparse
from functools import cache
from itertools import product
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
BIN=CORE/".lake/build/bin"
MASK=2**64-1

sys.path.insert(0, str(CORE.parent))
from core.bench.held_owners import held_pair
from core.tests.integration.reference_cases import Call, check_calls, check_owner_calls, native_rows, owner_trace


@cache
def model(n,shape,limit,mode):
    order=[]
    inserted=[]
    for i in range(n):
        item=i if shape==0 else n-i-1 if shape==1 else i//2 if not i%2 else n-i//2-1
        inserted.append(item)
        pos=len(order);order.append(item)
        while pos and order[(pos-1)//2]<item:
            parent=(pos-1)//2
            order[pos]=order[parent]
            pos=parent
        order[pos]=item
    h=7;events=[]
    def mix(x):
        nonlocal h
        h=(33*h+x)&MASK
    mix(n+2);mix(n)
    step=0
    while True:
        mix(len(order))
        if not order or step==limit:break
        back=(mode&1)^((step&1) if mode>=2 else 0)
        item=order.pop(-1 if back else 0)
        events.append(item);mix(item);step+=1
    events.extend(order)
    mix(n+2);mix(0);mix(n+2);mix(1);mix(n)
    events.append(n)
    return h,inserted,events

def check(tmp,sanitize):
    cc=os.getenv('CC','cc')
    flags=['-fsanitize=address,undefined','-fno-sanitize-recover=all'] if sanitize else []
    stock=tmp/'stock';native=tmp/'native'
    sp.run([os.getenv('RUSTC','rustc'),'--edition=2021','-O',HERE/'stock.rs','-o',stock],check=True)
    (tmp/'unit.c').write_bytes(sp.check_output([BIN/'nativeC','export',HERE/'probe.vive','heap_drain_trace','vive_drain']))
    sp.run([cc,'-O2','-std=c11',*flags,'-I',CORE/'runtime','-I',tmp,HERE/'audit.c','-o',native],check=True)
    cases=[(n,shape,limit,mode) for n in (0,1,3,8,17,31)
           for shape,limit,mode in product(range(3),sorted({0,1,n//2,n,MASK}),range(4))]
    trials=[]
    for case,oracle in zip(cases,native_rows(stock,cases),strict=True):
        h,_,_=model(*case)
        assert int(oracle)==h,(case,oracle,h)
        trials.extend((*case,deny) for deny in range(-1,case[0]+3))
    calls = []
    for trial, row in zip(trials, native_rows(native,trials), strict=True):
        n,*_,deny=trial;h,inserted,events=model(*trial[:-1])
        ok, digest, attempts, observed = owner_trace(row)
        complete=deny<0 or deny>=n+2
        prefix=inserted[:max(0,deny-1)] if not complete else inserted+[n]
        expected=[(i+1,16,v) for i,v in enumerate(prefix)]
        assert (ok,digest,attempts)==(complete,h if complete else 0,n+2 if complete else deny+1),trial
        assert sorted(observed)==sorted(expected),(trial,observed,expected)
        if complete:
            assert [v for _,_,v in observed]==events,(trial,observed,events)
        calls.append(Call("heap_drain_trace", trial[:-1], h if complete else None, fuel=3_000_000, deny=deny))
    refs = len(check_calls(HERE/"probe.vive", calls, CORE))
    retained,originals=map(int,native_rows(native,trials,'--summary')[0].split())
    print(len(cases),'stock;',len(trials),'allocator histories;',refs,'Reference;',retained,'retained backings;',originals,'original payload reads')
    (tmp/'unit.c').write_bytes(sp.check_output([BIN/'nativeC','export',HERE/'held.vive','held_trace','vive_shift']))
    held=tmp/'held'
    sp.run([cc,'-O2','-std=c11',*flags,'-I',CORE/'runtime','-I',tmp,HERE.parent/'vector-shifts/audit.c','-o',held],check=True)
    cases=[(*case,0) for case in product((0,1,MASK),(0,2,MASK),(0,1))]
    trials=[(*case,deny) for case in cases for deny in range(-1,4)]
    for case,row in zip(cases,native_rows(stock,cases,'--held'),strict=True):
        assert int(row) == held_pair(case, -1)[1], (case, row)
    refs = check_owner_calls(CORE, HERE/"held.vive", "held_trace", held, trials, held_pair, fuel=3_000_000)
    print(len(cases),'held stock;',len(trials),'held original ownership histories;',refs,'held Reference')

def refusals(tmp):
    module='std.binary_heap (BinaryHeap, HeapDrain, heap_drain, heap_drain_close, heap_len)\nimport std.vector_into_iter (VectorDrain)'
    examples=[
        ('drop','pub proc bad(d:HeapDrain<word>) ok - err -\n  drop d\n  return ok','no implicit disposer'),
        ('close obligation','resource Duty order rank:word\npub proc bad(d:HeapDrain<Duty>, h?:BinaryHeap<Duty>) ok h err d\n  call heap_drain_close<Duty> d h ?\n  return ok','no implicit disposer'),
        ('forge','pub proc bad(v:VectorDrain<word>, d?:HeapDrain<word>) ok d err v\n  pack d v\n  return ok','private'),
        ('heap loan','pub proc bad(h:BinaryHeap<word>, d?:HeapDrain<word>) ok d err h\n  locals r:ref<BinaryHeap<word>>\n  ref.local r h\n  call heap_drain<word> h d -> done fail\ndone:\n  drop r\n  return ok\nfail:\n  drop r\n  return err','live read span or reference'),
        ('reuse','pub proc bad(h:BinaryHeap<word>, d?:HeapDrain<word>) ok d err h\n  locals sz:word\n  call heap_drain<word> h d ?\n  call heap_len<word> h sz -> done done\ndone:\n  return ok','not definitely live'),
    ]
    for name,body,diagnostic in examples:
        f=tmp/'bad.vive';f.write_text('import '+module+'\n'+body+'\nend\n')
        result=sp.run([BIN/'vive','check',f],text=True,capture_output=True)
        assert result.returncode==1 and diagnostic in result.stderr,(name,result.stderr)
    print(len(examples),'rejected clients')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--sanitize',action='store_true')
    args=p.parse_args()
    with tempfile.TemporaryDirectory() as d:
        tmp=Path(d);refusals(tmp);check(tmp,args.sanitize)
