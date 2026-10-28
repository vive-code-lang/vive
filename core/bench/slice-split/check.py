"""Compare predicate order, original slices, payload custody and refill-free traversal."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import re
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BIN = CORE/".lake/build/bin"
MAX = (1 << 64)-1


def run(exe, cases):
    data = "".join(" ".join(map(str, c))+"\n" for c in cases)
    return sp.check_output([exe], text=True, input=data).splitlines()


def receiver(tmp):
    direction = """eq walk 1 -> back alternating
alternating:
  lt walk 2 -> forward choose
choose:
  and back i 1
  eq walk 2 -> side flip
flip:
  xor back back 1
side:
  eq back 0 -> forward back
back:
  call slice_split_next_back<owner> data it scan -> search done"""
    visitor = (HERE/"visit.vive.in").read_text()
    guests = [visitor.replace("@NAME@", name).replace("@D@", kind).replace("@DIRECTION@", step)
              for name, kind, step in [("visit_all","SplitBothEnds",direction),
                                       ("visit_limited","SplitAtMost","jump forward")]]
    source = tmp/"probe.vive"
    src = (HERE/"trace.vive.in").read_text().replace("@STD@", os.path.relpath(CORE/"std/slice_split_predicate.vive", tmp))
    source.write_text(src.replace("@VISITORS@", "\n".join(guests)))
    return source


def cases_and_denials():
    cases = set()
    for n in (0, 1, 2, 5, 9, 17):
        spans = {(0,n),(n,0),(n//3,n-n//3),(0,min(2,n)),(min(n,1),max(0,n-2)),(n+1,0),(0,MAX)}
        for first, size in spans:
            for kind in range(4):
                limits = (0,1,2,4,n+1,MAX) if kind >= 2 else (MAX,)
                walks = (0,) if kind >= 2 else range(4)
                for limit, walk, pred, stop in product(limits, walks, range(4), {0,1,3,n+2}):
                    cases.add((n,first,size,kind,limit,walk,pred,stop))
    cases = sorted(cases)
    trials = [(c,-1) for c in cases]
    for n in (0,1,5,17):
        c = (n,0,n,0,MAX,0,3,n+2)
        trials.extend((c,k) for k in range(n+2))
    return cases, trials


def check(tmp, sanitize, src=None, rust_source=None, corpus=cases_and_denials):
    src = src or receiver(tmp)
    sp.run([BIN/"vive","check",src],check=True)
    source = sp.check_output([BIN/"nativeC","export",src,"split_trace","vive_split"],text=True)
    name = sp.check_output(["lean","--run",HERE.parent/"slice-match/query-only/Worker.lean",src,"split_trace","predicate"],text=True).strip()
    signature = rf"(static inline bool {name}\(const vv_ref_[0-9]+ \*restrict a0,[^\n]*\) \{{)"
    observed, applied = re.subn(signature, r"\1\n  observed_predicate(*a0);", source)
    assert applied == 1, name
    flags = ["-fsanitize=address,undefined","-fno-sanitize-recover=all"] if sanitize else []
    for name, text in [("pristine",source),("observed",observed)]:
        (tmp/"unit.c").write_text(text)
        sp.run([os.getenv("CC","clang"),"-O2","-std=c11",*flags,*(["-DPRISTINE"] if name=="pristine" else []),
                "-I",CORE/"runtime","-I",tmp,HERE/"audit.c","-o",tmp/name],check=True)
    sp.run([os.getenv("RUSTC","rustc"),"--edition=2021","-O",rust_source or HERE/"stock.rs","-o",tmp/"rust"],check=True)
    cases, trials = corpus()
    stock = iter(run(tmp/"rust",cases))
    gold = {c:(next(stock),next(stock),next(stock)) for c in cases}
    assert next(stock,None) is None
    data = [(*c,d) for c,d in trials]
    plain, live = iter(run(tmp/"pristine",data)), iter(run(tmp/"observed",data))
    count = dict(reference=0, probes=0, nonempty_chunks=0, empty_chunks=0, resident_views=0, drops=0,
                 allocation_refusals=0, invalid_subslices=0, no_predicate_remainders=0)
    for i,(c,denial) in enumerate(trials):
        n, first, amount, kind, limit, walk, pred, stop = c
        stock_head, expected_probes, expected_chunks = gold[c]
        header = next(plain)
        assert not next(plain) and not next(plain)
        assert next(live)==header
        probes, chunks = next(live), next(live)
        ok,h,attempts,*released = header.split()
        calls = (n+1 if n else 0)
        failed = 0<=denial<calls
        assert int(attempts)==(denial+1 if failed else calls)
        allocated = max(0,denial-1) if failed else n
        assert [tuple(map(int,v.split(","))) for v in released] == [(1+j,16,j) for j in reversed(range(allocated))], (c,denial,header)
        assert f"{ok} {h}" == ("0 0" if failed else stock_head), (c,denial,header,stock_head)
        assert probes == ("" if failed else expected_probes), (c,denial,probes,expected_probes)
        assert chunks == ("" if failed else expected_chunks), (c,denial,chunks,expected_chunks)
        counts = [int(x.split(",")[1]) for x in chunks.split()]
        count["drops"] += len(released)
        count["allocation_refusals"] += failed
        count["invalid_subslices"] += not failed and ok=="0"
        count["probes"] += len(probes.split())
        count["nonempty_chunks"] += sum(v>0 for v in counts)
        count["empty_chunks"] += counts.count(0)
        count["resident_views"] += sum(counts)
        count["no_predicate_remainders"] += bool(kind>=2 and limit==1 and chunks and not probes)
        if i % max(1,len(trials)//64)==0 or denial>=0:
            flag=["--deny-allocation",str(denial)] if denial>=0 else []
            ref=json.loads(sp.check_output([BIN/"nativeC","reference",src,"split_trace",*map(str,c),*flag,"--fuel","4000000"]))
            assert ref == {"status":"ok" if ok=="1" else "err","result":int(h) if ok=="1" else None},(c,denial,ref,header)
            count["reference"]+=1
    assert next(plain,None) is None and next(live,None) is None
    print(len(cases),"actual Rust histories;",len(trials),"pristine and observed histories each;",json.dumps(count,sort_keys=True))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize",action="store_true")
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:check(Path(tmp),args.sanitize)
