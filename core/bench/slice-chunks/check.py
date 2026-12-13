"""Compare every yielded range and exact remainder to Rust's four shared chunk iterators."""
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


def refusals(tmp):
    imported = ("import std.owned_vector (Vector)\n"
                "import std.slice_chunks (SliceChunks, SliceChunksExact, slice_chunks_exact, "
                "slice_rchunks_exact, slice_chunks_exact_remainder)\n")
    common=("proc bad in data:slice<word> other:slice<word> width:word ok = err =\n"
            "  locals it:SliceChunksExact<word>@data rest:slice<word>\n"
            "  call slice_rchunks_exact<word> data width it else no_iter\n")
    end="\nfinish:\n  fault\nno_iter:\n  fault\n"
    programs=[
        (common+"  call slice_chunks_exact_remainder<word> other it rest -> finish finish"+end+"end\n","different view"),
        ("proc bad in vec:Vector<word> width:word ok = err =\n"
         "  locals data:slice<word> it:SliceChunksExact<word>@data\n"
         "  slice.open data vec 0 0 else no_data\n"
         "  call slice_chunks_exact<word> data width it else no_iter\n"
         "  drop data\n  fault\nno_data:\n  fault\nno_iter:\n  fault\nend\n",
         "live read span or reference"),
        (common.replace("rest:slice<word>","rest:slice<word> ordinary:SliceChunks<word>@data")+
         "  move it ordinary\n  fault"+end+"end\n","expected SliceChunksExact<word>, found SliceChunks<word>"),
    ]
    for i,(code,reason) in enumerate(programs):
        f=tmp/f"refusal{i}.vive";f.write_text(imported+code)
        r=sp.run([BIN/"vive","check",f],text=True,capture_output=True)
        assert r.returncode==1 and reason in r.stderr,(i,reason,r.stderr)
    return len(programs)


def check(tmp,sanitize):
    negative=refusals(tmp)
    sp.run([os.getenv("RUSTC","rustc"),"--edition=2021","-O",HERE/"stock.rs","-o",tmp/"stock"],check=True)
    (tmp/"unit.c").write_bytes(sp.check_output([BIN/"nativeC","export",HERE/"probe.vive","chunks_trace","vive_chunks"]))
    flags=["-fsanitize=address,undefined","-fno-sanitize-recover=all"] if sanitize else []
    sp.run([os.getenv("CC","cc"),"-std=c11","-O2",*flags,"-I",tmp,"-I",CORE/"runtime",HERE/"audit.c","-o",tmp/"native"],check=True)
    cases=sorted({(n,f,l,w,k,bits) for n in (0,1,3,8,13) for f,l,w,k,bits in product(
        {0,1,n//2,n,MASK},{0,1,n//2,n,n+1,MASK},{0,1,2,3,n,n+1,MASK},range(4),(0,1,5,MASK))})
    expected=dict(zip(cases,native_rows(tmp/"stock",cases),strict=True));histories=[(*c,-1) for c in cases]
    focus=[(8,0,8,3,k,5) for k in range(4)]+[(13,1,6,2,3,MASK)]
    for c in focus:
        histories.extend((*c,d) for d in range(c[0]+2))
    lines = iter(native_rows(tmp / "native", histories))
    refs = []
    views = 0
    for c, line, regions in zip(histories, lines, lines, strict=True):
        n, f, length, width, kind, bits, denied = c
        calls = n + int(n > 0)
        refused = 0 <= denied < calls
        status, value, *ranges = ["0", "0"] if refused else expected[c[:-1]].split()
        ok, h, attempts, events = owner_trace(line)
        assert (ok, h, attempts) == (int(status), int(value), denied + 1 if refused else calls), (c, line)
        assert regions.split() == ranges, (c, regions, ranges)
        assert sorted(events) == [(i+1, 16, i) for i in range(n) if not refused or i+1 < denied], (c, events)
        views += len(ranges)
        refs.append(Call("chunks_trace", c[:-1], h if ok else None, fuel=3_500_000, deny=denied))
    check_calls(HERE / "probe.vive", refs, CORE)
    summary,=native_rows(tmp/"native",histories,"--summary");physical,addresses=map(int,summary.split())
    assert views==physical and addresses>0
    print(len(cases),"stock Rust ranges;",len(histories),"native histories;",len(refs),"Reference;",negative,
          "checker refusals;",views,"returned ranges;",addresses,"original payload addresses")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--sanitize",action="store_true")
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp).resolve(), p.parse_args().sanitize)
