"""Check drop order, owner identity and reuse of a cleared list against Rust."""
import json
import os
from pathlib import Path
import subprocess as sp
import sys

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "clear.vive"

def run(args, **kw):
    return sp.run(args, text=True, capture_output=True, check=True, **kw).stdout

def grade(issuer, out):
    out.mkdir()
    bins = issuer / ".lake/build/bin"
    rust = os.environ["RUSTC"]
    version = run([rust, "--version"]).strip()
    assert version.startswith("rustc 1.88.0 ")
    checked = run([bins/"vive", "check", SOURCE]).strip()
    native = bins/"nativeC"
    (out/"unit.c").write_text(run([native, "export", SOURCE, "list_clear_history", "vive_clear_history"]))
    (out/"driver.c").write_text("""#define VIVE_OWNER_TRACE_CAPACITY 128
#include "owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t n, mode;
    int deny;
    while (scanf("%" SCNu64 " %" SCNu64 " %d", &n, &mode, &deny) == 3) {
        uint64_t result = 0;
        trace_begin(deny);
        bool ok = vive_clear_history(n, mode, &result);
        trace_print(ok, result);
    }
}
""")
    oracle = out/"stock"
    run([rust, "--edition=2021", "-O", HERE/"clear.rs", "-o", oracle])
    cases = [(n, mode, denied) for n in (*range(13), 17, 23, 32) for mode in range(4)
             for denied in range(-1, 3+n+2*(n//2))]
    wire = "".join(f"{n} {mode} {deny}\n" for n,mode,deny in cases)
    (out/"cases.txt").write_text(wire)
    stock = run([oracle], input=wire)
    (out/"rust.txt").write_text(stock)
    releases = 0
    references = []
    for role, flags in [("release", ["-O3"]), ("fatal", ["-O2", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"])]:
        exe = out/role
        run([os.environ["CC"], *flags, "-std=c11", "-I", issuer/"runtime", "-I", HERE.parent/"owned-vector",
             out/"driver.c", "-o", exe])
        observed = run([exe], input=wire)
        (out/(role+".txt")).write_text(observed)
        for i, ((n,mode,deny), expected, row) in enumerate(zip(cases, stock.splitlines(), observed.splitlines(), strict=True)):
            ok, value, *ids = map(int, expected.split())
            fields = row.split()
            count = 3+n+2*(n//2) if deny<0 else deny+1
            events = [tuple(map(int, field.split(","))) for field in fields[3:]]
            assert (list(map(int, fields[:3])), events) == ([ok,value,count], [(id+2,16,id) for id in ids]), (n,mode,deny,row,expected)
            if role == "release":
                releases += len(events)
                if deny < 0 or i%29 == 0:
                    flags = ["--deny-allocation", str(deny)] if deny>=0 else []
                    ref = json.loads(run([native, "reference", SOURCE, "list_clear_history", str(n), str(mode), *flags, "--fuel", "5000000"]))
                    assert ref == {"status":"ok" if ok else "err", "result":value if ok else None}, (n,mode,deny,ref)
                    references.append([n,mode,deny,ref])
    (out/"reference.json").write_text(json.dumps(references,indent=2)+"\n")
    forbidden = HERE/"clear-mandatory.vive"
    diagnostics = {}
    for name, cmd in (("check",[bins/"vive","check",forbidden]), ("reference",[native,"reference",forbidden,"forbidden"]),
                      ("export",[native,"export",forbidden,"forbidden","vive_bad"])):
        proc = sp.run(cmd, capture_output=True, text=True)
        assert proc.returncode == 1 and "no implicit disposer" in proc.stderr,(name,proc.stderr)
        diagnostics[name] = proc.stderr.strip()
    q = dict(source=run(["git","-C",HERE,"rev-parse","HEAD"]).strip(), issuer=run(["git","-C",issuer,"rev-parse","HEAD"]).strip(),
             rust=version, checked=checked, ordinary=sum(d==-1 for _,_,d in cases), refused=sum(d>=0 for _,_,d in cases),
             releases=releases, references=len(references), mandatory_disposal=diagnostics)
    (out/"qualification.json").write_text(json.dumps(q,indent=2)+"\n")
    print(json.dumps(q))

if __name__ == "__main__":
    grade(*map(Path, sys.argv[1:]))
