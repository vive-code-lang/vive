"""Check the Rust multiset, direct resident loans, prompt releases and heap recovery."""
import argparse
from collections import Counter
from itertools import product
import json
import os
from pathlib import Path
import re
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BIN = CORE / ".lake/build/bin"
MASK = 2**64 - 1


def values(text):
    return [int(x) for x in text.split(",") if x]


def pairs(text):
    return [tuple(map(int, x.split(":"))) for x in text.split(",") if x]


def expected(initial, visits, mode):
    survivors = Counter(initial)
    releases = []
    removed = 0
    for step, value in enumerate(visits):
        releases.append(removed)
        keep = (True, False, value % 2 == 0, (value + step) % 4 != 0)[mode]
        if not keep:
            survivors[value] -= 1
            removed += 1
    n = len(initial)
    final = sorted(survivors.elements(), reverse=True)
    h = 7
    for v in (n, n + 2, len(final), n + 2, *final):
        h = (33*h + v) & MASK
    return h, releases


def run(exe, rows):
    return sp.check_output([exe], text=True, input="".join(" ".join(map(str, r))+"\n" for r in rows)).splitlines()


def check(tmp, sanitize):
    source = HERE / "probe.vive"
    sp.run([BIN/"vive", "check", source], check=True)
    unit = sp.check_output([BIN/"nativeC", "export", source, "retain_trace", "vive_retain"], text=True)
    symbol = sp.check_output(["lean","--run",HERE.parent/"slice-match/query-only/Worker.lean",
                              source,"retain_trace","decide"], text=True).strip()
    signature = rf"(static inline bool {symbol}\(const vv_ref_[0-9]+ \*restrict a0,[^\n]*\) \{{)"
    observed, replacements = re.subn(signature,r"\1\n  predicate_site(*a0);",unit)
    assert replacements == 1
    flags = ["-fsanitize=address,undefined","-fno-sanitize-recover=all"] if sanitize else []
    for name, code in (("pristine",unit),("observed",observed)):
        (tmp/"unit.c").write_text(code)
        sp.run([os.getenv("CC","cc"),"-O2","-std=c11",*flags,*(["-DPRISTINE"] if name=="pristine" else []),
                "-I",CORE/"runtime","-I",tmp,HERE/"audit.c","-o",tmp/name], check=True)
    sp.run([os.getenv("RUSTC","rustc"),"--edition=2021","-O",HERE/"stock.rs","-o",tmp/"stock"],check=True)
    cases = sorted((n,shape,limit,mode) for n in (0,1,2,3,7,16,31)
                   for shape,limit,mode in product(range(3),sorted({0,1,3,n//2,n,n+1,MASK}),range(4)))
    gold = {}
    for case, line in zip(cases,run(tmp/"stock",cases),strict=True):
        h,initial,visited = line.split("|")
        seq, calls = values(initial), values(visited)
        assert calls == seq[:case[2]] and int(h)==expected(seq,calls,case[3])[0]
        gold[case] = int(h)
    trials = [(*c,-1) for c in cases]
    for n in (0,7,16):
        trials.extend((n,2,n,2,denial) for denial in range(n+2))
    pristine = run(tmp/"pristine",trials)
    observed = run(tmp/"observed",trials)
    originals = references = refused = parity = 0
    for i,(row,plain,audit) in enumerate(zip(trials,pristine,observed,strict=True)):
        n,shape,limit,mode,denial = row
        head,initial,seen,events = audit.split("|")
        phead,pinitial,pseen,pevents = plain.split("|")
        assert (head,initial,events)==(phead,pinitial,pevents) and pseen==""
        ok,h,attempts = map(int,head.split())
        valid = not 0 <= denial <= n
        ids = [i if shape==0 else n-i-1 if shape==1 else i&3 for i in range(n)]
        count = n if valid else max(0,denial-1)
        assert bool(ok)==valid and attempts==(n+1 if valid else denial+1)
        assert sorted(pairs(events))==[(j+1,ids[j]) for j in range(count)]
        seq = values(initial)
        if valid:
            assert Counter(seq)==Counter(ids)
            visits = list(reversed(seq))[:limit]
            want, releases = expected(seq,visits,mode)
            assert pairs(seen)==list(zip(visits,releases,strict=True)) and h==want
            originals += len(visits)
            if limit==0 or limit>=n and mode<3:
                assert h==gold[row[:4]]
                parity += 1
        else:
            assert h == 0 and not seq and not seen
            refused += 1
        if i%23==0 or denial>=0:
            args = ["--deny-allocation",str(denial)] if denial>=0 else []
            result=json.loads(sp.check_output([BIN/"nativeC","reference",source,"retain_trace",*map(str,row[:4]),
                                               *args,"--fuel","4000000"]))
            assert result==dict(status="ok" if valid else "err",result=h if valid else None)
            references += 1
    print(f"{len(cases)} stock; {len(trials)} pristine and observed each; {parity} direct Rust digests; "
          f"{references} Reference; {originals} original predicate slots; {refused} allocation refusals")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--sanitize",action="store_true")
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp),ap.parse_args().sanitize)
