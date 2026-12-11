"""Compare the checked word fill and seed protocol on wraps, overflow and allocator denials."""
from pathlib import Path
import json
import os
import subprocess
import sys

from client import fixture

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[2]))
from core.bench.host_oracle import check_word_images

issuer, out = map(Path, sys.argv[1:])
out.mkdir()
maximum = (1 << 64) - 1

def run(argv, input=None):
    p = subprocess.run(argv, input=input, capture_output=True, text=True)
    if p.returncode:
        raise RuntimeError((list(map(str,argv)),p.returncode,p.stdout[-240:],p.stderr[-1400:]))
    return p.stdout

def tape(cases):
    return "".join(" ".join(map(str,c)) + "\n" for c in cases)

def histories(kind):
    for n in (0,1,4,7,8,17):
        cap = 1 << (n-1).bit_length() if n else 0
        for capacity in sorted({cap, 2*cap+2}):
            for pivot in (sorted({0,n//2,n}) if kind == "deque" else [0]):
                for target in sorted({0,max(0,n-1),n,n+1,n+4,2*n+1,maximum}):
                    yield n,capacity,pivot,target,0,0,-1

summary = {}
for kind in ("vector","deque"):
    cases = list(histories(kind))
    report = {}
    for direct in (False, True):
        flavor = "words" if direct else "generic"
        path = out/(kind+"-"+flavor)
        path.mkdir()
        src = fixture(path,kind,"word",interrupt=False,repeated_words=direct)
        bins = issuer/".lake/build/bin"
        run([bins/"vive","check",src])
        (path/"unit.c").write_text(run([bins/"nativeC","export",src,"resize_trace","vive_resize"]))
        for mode,flags in (("release",["-O3"]),("sanitized",["-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all"])):
            run([os.environ["CC"],*flags,"-std=c11","-I",issuer/"runtime","-I",path,
                 here/"native.c","-o",path/mode])
        normal = run([path/"release"],tape(cases))
        assert run([path/"sanitized"],tape(cases)) == normal
        denies, refs = [], []
        for c,line in zip(cases,normal.splitlines(),strict=True):
            n,cap,pivot,target,*_ = c
            prefix,tail = line.split("|")
            ok,result,attempts = map(int,prefix.split())
            length = n if target==maximum else target
            items = [*range(min(n,length)), *([60000]*max(0,length-n))]
            assert ok == 1 and result == (length<<32 | (3 if target==maximum else 1))
            assert list(map(int,tail.split())) == items
            denies.extend((*c[:-1],i) for i in range(attempts))
            if n in (0,7,17) and cap in (0,8,32) and pivot in (0,n//2) and target in (0,n+1,n+4,maximum):
                refs.append((c[:-1], result, items))
        denied = run([path/"release"],tape(denies))
        assert run([path/"sanitized"],tape(denies)) == denied
        (path/"normal.tsv").write_text(normal)
        (path/"denied.tsv").write_text(denied)
        count = check_word_images(issuer, src, "resize_trace", path, refs, fuel=1_000_000)
        reference = f"{count} exact Reference sequences and balanced owner histories"
        report[flavor] = dict(normal=len(cases),denied=len(denies),reference=reference)
    generic,words = out/(kind+"-generic"),out/(kind+"-words")
    for output in ("normal.tsv","denied.tsv"):
        assert (generic/output).read_bytes() == (words/output).read_bytes()
    summary[kind] = report
    print(kind,report,flush=True)
(out/"qualification.json").write_text(json.dumps(summary,indent=2)+"\n")
