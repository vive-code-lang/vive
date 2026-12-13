"""Compare heap storage, allocation refusal, owner settlement and shared slice origins."""
import argparse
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
from core.tests.integration.reference_cases import Call, check_calls, native_rows, owner_trace


def expected(case, deny, reference=False):
    n, cap, extra, mode=case
    original={}
    heap=[]
    events=[]
    calls=0
    def allocate():
        nonlocal calls
        calls+=1
        return calls-1!=deny
    def put(i):
        nonlocal cap
        token=calls
        if not allocate():return False
        original[i]=(token,16,i)
        if len(heap)==cap:
            if not allocate():
                events.append(original[i])
                return False
            cap=max(4,2*cap) if not cap else 2*cap
        heap.append(i)
        j=len(heap)-1
        while j:
            par=(j-1)//2
            if heap[par]>=i:break
            heap[j]=heap[par]
            j=par
        heap[j]=i
        return True
    def failed():
        return False,0,calls,events+[original[i] for i in reversed(heap)]
    def snapshot(h):
        for x in [len(heap),max(heap,default=-1)+1,sum((i+1)**2 for i in heap)]:
            h=(h*33+x)&MASK
        return h
    if cap and not allocate():return failed()
    for i in range(n):
        if not put(i):return failed()
    h=snapshot(7)
    if mode>=2:
        events.extend(original[i] for i in heap)
        heap.clear()
    need=len(heap)+extra
    ok=True
    if need>MASK:
        ok=False
    elif need>MASK//16:
        # Reference numbers nonempty abstract requests, including requests
        # too large for a native element-count times stride allocation.
        if reference:allocate()
        ok=False
    elif need>cap:
        ok=allocate()
        if ok:cap=need if mode&1 else max(need,2*cap if cap else 4)
    h=snapshot((h*33+int(ok))&MASK)
    if not put(n):return failed()
    h=snapshot(h)
    for i in sorted(heap,reverse=True):
        h=(h*33+i)&MASK
        events.append(original[i])
    return True,h,calls,events


def refusals(tmp):
    lib='std.binary_heap (BinaryHeap, heap_as_slice, heap_clear, heap_reserve)'
    body='pub proc bad(q:BinaryHeap<word>) ok = err =\n  locals v:ref<BinaryHeap<word>> s:slice<word> n:word\n  ref.local v q\n  call heap_as_slice<word> v s else fail\n'
    use='  slice.len n s\n  drop s\n  fault'
    cases=[
        (body+'  drop v\n'+use, "'v' has a live read span or reference"),
        (body+'  set n 9\n  call heap_reserve<word> q n else fail\n'+use, "'q' has a live read span or reference"),
        (body+'  call heap_clear<word> q else fail\n'+use, "'q' has a live read span or reference"),
        ('resource Held data:owner\npub proc bad(q:BinaryHeap<Held>) ok = err =\n  call heap_clear<Held> q else fail\n  return ok', "disposer"),
    ]
    for text,reason in cases:
        path=tmp/"bad.vive";path.write_text(f'import {lib}\n'+text+'\nfail:\n  fault\nend\n')
        result=sp.run([BIN/"vive","check",path],text=True,capture_output=True)
        assert result.returncode==1 and reason in result.stderr,(reason,result.stderr)
    return len(cases)


def check(tmp,sanitize):
    negative=refusals(tmp)
    stock,native=tmp/"stock",tmp/"native"
    sp.run([os.getenv("RUSTC","rustc"),"--edition=2021","-O",HERE/"stock.rs","-o",stock],check=True)
    (tmp/"unit.c").write_bytes(sp.check_output([BIN/"nativeC","export",HERE/"probe.vive","heap_storage_trace","vive_storage"]))
    flags=["-fsanitize=address,undefined","-fno-sanitize-recover=all"] if sanitize else []
    sp.run([os.getenv("CC","cc"),"-O2","-std=c11",*flags,"-I",tmp,"-I",CORE/"runtime",HERE/"audit.c","-o",native],check=True)
    cube=[(n,cap,extra,mode) for n in (0,1,3,8,17,31)
          for cap,extra,mode in product(sorted({n,n+3}),sorted({0,1,n,n+4,MASK}),range(4))]
    trials=[]
    for case,row in zip(cube,native_rows(stock,cube),strict=True):
        ok,h,calls,_=expected(case,-1)
        assert ok and int(row)==h,(case,row,h)
        trials.extend((*case,d) for d in range(-1,calls+1))
    refs = []
    for case, row in zip(trials, native_rows(native, trials), strict=True):
        args, deny = case[:-1], case[-1]
        ok, h, attempts, events = expected(args, deny)
        status, digest, observed, actual = owner_trace(row)
        assert (status, digest, observed) == (ok, h, attempts), (case, row, h, attempts)
        assert (actual == events if ok else sorted(actual) == sorted(events)), (case, actual, events)
        ok, h, _, _ = expected(args, deny, reference=True)
        refs.append(Call("heap_storage_trace", args, h if ok else None, deny=deny, fuel=3_000_000))
    refcount = len(check_calls(HERE/"probe.vive", refs, CORE))
    summary,=native_rows(native,trials,"--summary")
    reads,retained,empty=map(int,summary.split());assert reads and retained and empty
    print(len(cube),"Rust cases;",len(trials),"native allocation histories;",refcount,"Reference;",negative,
          "checker refusals;",reads,"original owner observations;",retained,"retained backings;",empty,"empty views")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--sanitize",action="store_true")
    with tempfile.TemporaryDirectory() as folder:check(Path(folder),p.parse_args().sanitize)
