"""Check mixed-end drain, ownership transfer, recovery and reuse against Rust."""
import argparse
from functools import cache
from itertools import product
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
BIN=CORE/".lake/build/bin"
MASK=2**64-1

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

def invoke(exe,cases,*args):
    text=''.join(' '.join(map(str,case))+'\n' for case in cases)
    return sp.check_output([exe,*args],input=text,text=True).splitlines()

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
    for case,oracle in zip(cases,invoke(stock,cases),strict=True):
        h,_,_=model(*case)
        assert int(oracle)==h,(case,oracle,h)
        trials.extend((*case,deny) for deny in range(-1,case[0]+3))
    refs=0
    for index,(trial,row) in enumerate(zip(trials,invoke(native,trials),strict=True)):
        n,*_,deny=trial;h,inserted,events=model(*trial[:-1])
        ok,digest,attempts,*tokens=row.split()
        observed=[tuple(map(int,t.split(','))) for t in tokens]
        complete=deny<0 or deny>=n+2
        prefix=inserted[:max(0,deny-1)] if not complete else inserted+[n]
        expected=[(i+1,16,v) for i,v in enumerate(prefix)]
        assert (int(ok),int(digest),int(attempts))==(complete,h if complete else 0,n+2 if complete else deny+1),trial
        assert sorted(observed)==sorted(expected),(trial,observed,expected)
        if complete:
            assert [v for _,_,v in observed]==events,(trial,observed,events)
        if index%67==0 or n==0 and trial[1:4]==(0,0,0):
            controls=['--deny-allocation',str(deny)] if deny>=0 else []
            result=json.loads(sp.check_output([BIN/'nativeC','reference',HERE/'probe.vive','heap_drain_trace',*map(str,trial[:-1]),
                                               *controls,'--fuel','3000000']))
            assert result==dict(status='ok' if complete else 'err',result=h if complete else None),(trial,result)
            refs+=1
    retained,originals=map(int,invoke(native,trials,'--summary')[0].split())
    print(len(cases),'stock;',len(trials),'allocator histories;',refs,'Reference;',retained,'retained backings;',originals,'original payload reads')
    (tmp/'unit.c').write_bytes(sp.check_output([BIN/'nativeC','export',HERE/'held.vive','held_trace','vive_shift']))
    held=tmp/'held'
    sp.run([cc,'-O2','-std=c11',*flags,'-I',CORE/'runtime','-I',tmp,HERE.parent/'vector-shifts/audit.c','-o',held],check=True)
    cases=[(*case,0) for case in product((0,1,MASK),(0,2,MASK),(0,1))]
    trials=[(*case,deny) for case in cases for deny in range(-1,4)]
    for case,row in zip(cases,invoke(stock,cases,'--held'),strict=True):
        a,b,_,_=case
        assert int(row)==((7*33+b)*33+a)&MASK,(case,row)
    refs=0
    for case,row in zip(trials,invoke(held,trials),strict=True):
        a,b,_,_,deny=case
        ok=deny<0 or deny>=3
        h=((7*33+b)*33+a)&MASK if ok else 0
        status,value,attempts,*tokens=row.split()
        events=[tuple(map(int,t.split(','))) for t in tokens]
        assert (int(status),int(value),int(attempts))==(ok,h,3 if ok else deny+1),(case,row)
        assert events==([(2,16,b),(1,16,a)] if ok else [(1,16,a)] if deny==2 else []),(case,events)
        controls=['--deny-allocation',str(deny)] if deny>=0 else []
        result=json.loads(sp.check_output([BIN/'nativeC','reference',HERE/'held.vive','held_trace',*map(str,case[:-1]),
                                           *controls,'--fuel','3000000']))
        assert result==dict(status='ok' if ok else 'err',result=h if ok else None),(case,result)
        refs+=1
    print(len(cases),'held stock;',len(trials),'held original ownership histories;',refs,'held Reference')

def refusals(tmp):
    module=os.path.relpath(CORE/'std/binary_heap.vive',tmp)
    examples=[
        ('drop','proc bad in d:HeapDrain<word> ok - err -\n  drop d\n  return ok','no implicit disposer'),
        ('close obligation','resource Duty order rank:word\nproc bad in d:HeapDrain<Duty> h?:BinaryHeap<Duty> ok h err d\n  call heap_drain_close<Duty> d h ?\n  return ok','no implicit disposer'),
        ('forge','proc bad in v:VectorDrain<word> d?:HeapDrain<word> ok d err v\n  pack d v\n  return ok','private'),
        ('heap loan','proc bad in h:BinaryHeap<word> d?:HeapDrain<word> ok d err h\n  locals r:ref<BinaryHeap<word>>\n  ref.local r h\n  call heap_drain<word> h d -> done fail\ndone:\n  drop r\n  return ok\nfail:\n  drop r\n  return err','live read span or reference'),
        ('reuse','proc bad in h:BinaryHeap<word> d?:HeapDrain<word> ok d err h\n  locals sz:word\n  call heap_drain<word> h d ?\n  call heap_len<word> h sz -> done done\ndone:\n  return ok','not definitely live'),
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
