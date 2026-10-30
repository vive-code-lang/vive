"""Count the clear operation alone after matching Rust's owner and hole histories."""
from pathlib import Path
import json
import os
import re
import sys
from check_clear import HERE, run

def profile(issuer, out):
    out.mkdir()
    source = HERE/"clear_cost.vive"
    rust, cc = os.environ["RUSTC"], os.environ["CC"]
    version = run([rust,"--version"]).strip()
    assert version.startswith("rustc 1.88.0 ")
    unit = out/"unit.c"
    unit.write_text(run([issuer/".lake/build/bin/nativeC","export",source,"clear_region","vive_clear_region",
                         "--trust-foreign-module",source]))
    for label, file in [("unit",unit),("meter",HERE.parent/"utf8-owned-bytes/meter.c")]:
        run([cc,"-O3","-march=x86-64-v3","-std=c11","-I",issuer/"runtime","-c",file,"-o",out/(label+".o")])
    run(["ar","rcs",out/"libclear.a",out/"unit.o",out/"meter.o"])
    exe = out/"regions"
    run([rust,"--edition=2021","-C","opt-level=3","-C","target-cpu=x86-64-v3",HERE/"clear_cost.rs",
         "-L",out,"-l","static=clear","-o",exe])
    rows = []
    for n,mode,holes in [(0,0,0),(1,0,0),(9,1,0),(9,1,1),(255,0,0),(255,1,1),(1023,0,0),(1023,1,1)]:
        row = dict(n=n, mode=mode, holes=holes)
        outputs = {}
        for role in ("vive","rust"):
            stem = f"{n}-{mode}-{holes}-{role}"
            trace = out/(stem+".callgrind")
            outputs[role] = run(["valgrind","--tool=callgrind","--instr-atstart=no",
                                "--callgrind-out-file="+str(trace),exe,role,str(n),str(mode),str(holes)]).strip()
            row[role] = int(re.search(r"^totals: (\d+)",trace.read_text(),re.M)[1])
            assert row[role]>0
        assert outputs["vive"]==outputs["rust"],(row,outputs)
        row["result"] = outputs["vive"]
        rows.append(row)
    q = dict(source=run(["git","-C",HERE,"rev-parse","HEAD"]).strip(), issuer=run(["git","-C",issuer,"rev-parse","HEAD"]).strip(),
             rust=version, metric="Callgrind guest instructions for clearing the populated list. Setup, reuse, result and container destruction are outside.",rows=rows)
    (out/"qualification.json").write_text(json.dumps(q,indent=2)+"\n")
    print(json.dumps(rows))

if __name__ == "__main__":
    profile(*map(Path, sys.argv[1:]))
