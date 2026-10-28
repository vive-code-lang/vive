"""Check stock insertion order, original owner identities and allocation refusal."""
import argparse
import json
import os
from itertools import product
from pathlib import Path
import subprocess as sp
import tempfile

from check import BIN, CORE, HERE, MASK, fold, run


def expected(case, deny):
    cap, n, front, count, first, second = case
    cap = 1 << (cap-1).bit_length() if cap else 0
    attempts, head, h = 0, 0, 7
    queue, released, takes = [], [], []
    growth_denied = invalid = 0

    def allocate():
        nonlocal attempts
        attempt = attempts
        attempts += 1
        return None if attempt == deny else attempt

    def settle(item):
        nonlocal h
        attempt, tag = item
        released.append((attempt, 16, tag))
        h = fold(fold(h, tag), tag)

    ok = not cap or allocate() is not None
    for i in range(n if ok else 0):
        attempt = allocate()
        if attempt is None:
            ok = False
            break
        item = (attempt, i & 1)
        if i < front:
            head = (head-1) % cap
            queue.insert(0, item)
        else:
            queue.append(item)

    for i, index in enumerate((first, second)[:count] if ok else ()):
        attempt = allocate()
        if attempt is None:
            ok = False
            break
        item = (attempt, (n+i) & 1)
        length = len(queue)
        accepted = index <= length
        invalid += not accepted
        if accepted and length == cap:
            if allocate() is None:
                accepted = False
                growth_denied += 1
            else:
                if head:
                    if head <= cap-head:
                        run_to_lift = range(head)
                        new_head = head
                    else:
                        run_to_lift = range(head, cap)
                        new_head = head+cap
                    for pos in run_to_lift:
                        takes.append((queue[(pos-head) % cap][0], pos))
                    head = new_head
                cap = cap * 2 if cap else 4
        h = fold(h, int(accepted))
        if not accepted:
            settle(item)
            continue
        prefix = index <= length-index
        walk = range(index) if prefix else range(length-1, index-1, -1)
        for k in walk:
            takes.append((queue[k][0], (head+k) % cap))
        if prefix:
            head = (head-1) % cap
        queue.insert(index, item)

    for i, item in enumerate(queue):
        takes.append((item[0], (head+i) % cap))
        settle(item)
    return (int(ok), h if ok else 0, attempts), released, takes, growth_denied, invalid


def check(tmp, sanitize):
    source = HERE / "trace.vive"
    (tmp/"unit.c").write_bytes(sp.check_output([BIN/"nativeC","export",source,"insert_trace","vive_insert_trace"]))
    flags = ["-fsanitize=address,undefined","-fno-sanitize-recover=all"] if sanitize else []
    sp.run([os.getenv("CC","cc"),"-O2","-std=c11",*flags,"-I",CORE/"runtime","-I",tmp,
            HERE/"insert_audit.c","-o",tmp/"insert"],check=True)
    sp.run([os.getenv("RUSTC","rustc"),"--edition=2021","-O",HERE/"insert.rs","-o",tmp/"stock"],check=True)
    cases=set()
    for n in (0,1,2,3,4,5,8,13):
        ends={0,1,n//2,max(0,n-1),n,n+1,MASK}
        for cap,front in product({n,n+3},{0,1,n//2,n}):
            cases.update((cap,n,front,1,i,0) for i in ends)
            cases.update((cap,n,front,2,i,j) for i,j in product(ends,ends))
    cases=sorted(cases)
    trials=[(case,-1) for case in cases]
    for case,digest in zip(cases,run(tmp/"stock",cases),strict=True):
        header,*_=expected(case,-1)
        assert header[0] and header[1]==int(digest),(case,digest,header)
        if case[3]==2 and case[4] in (case[1]//2,case[1]+1) and case[5]==case[1]//2:
            trials.extend((case,deny) for deny in range(header[2]+1))
    answers=run(tmp/"insert",[(*case,deny) for case,deny in trials])
    assert len(answers)==2*len(trials)
    refs=observed=failed=refused=invalid=0
    for i,(case,deny) in enumerate(trials):
        header,released,takes,growth,miss=expected(case,deny)
        words=answers[2*i].split()
        assert tuple(map(int,words[:3]))==header,(case,deny,words,header)
        assert [tuple(map(int,word.split(","))) for word in words[3:]]==released,(case,deny,words,released)
        actual=[tuple(map(int,x.split(","))) for x in answers[2*i+1].split()]
        assert actual==takes,(case,deny,actual,takes)
        observed+=len(takes);failed+=not header[0];refused+=growth;invalid+=miss
        if i%127==0 or growth and case[2]==case[1]//2:
            flags=["--deny-allocation",str(deny)] if deny>=0 else []
            a=json.loads(sp.check_output([BIN/"nativeC","reference",source,"insert_trace",*map(str,case),
                                        *flags,"--fuel","3500000"]))
            assert a==dict(status="ok" if header[0] else "err",result=header[1] if header[0] else None),(case,deny,a,header)
            refs+=1
    print(len(cases),"Rust comparisons;",len(trials),"native histories;",refs,"Reference;",observed,
          "original payload and slot observations;",failed,"allocation failures before insertion;",
          refused,"growth refusals retaining the candidate;",invalid,"out-of-bounds retentions")


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("--sanitize",action="store_true")
    with tempfile.TemporaryDirectory() as tmp:check(Path(tmp),ap.parse_args().sanitize)
