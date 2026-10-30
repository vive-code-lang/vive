"""Count an initialized mutable slice visit with real Rust word and Box controls."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]

def run(*argv):
    return subprocess.check_output(argv,text=True)

def profile(issuer,out):
    out.mkdir();cc,rust=os.environ["CC"],os.environ["RUSTC"]
    version=run(rust,"--version").strip();assert version.startswith("rustc 1.88.0 ")
    objects=[]
    src=HERE/"measure.vive"
    for kind in ["words","boxes"]:
        unit=out/(kind+".c")
        unit.write_text(run(issuer/".lake/build/bin/nativeC","export",src,"edit_"+kind,"vive_edit_"+kind,
                            "--trust-foreign-module",src))
        obj=out/(kind+".o");objects.append(obj)
        run(cc,"-O3","-march=x86-64-v3","-std=c11","-I",issuer/"runtime","-c",unit,"-o",obj)
    marker=out/"marker.o"
    run(cc,"-O3","-c",CORE/"bench/typed-slice-loans/lexical/rotation_meter.c","-o",marker)
    run("ar","rcs",out/"libedit.a",*objects,marker)
    exe=out/"client"
    run(rust,"--edition=2024","-O","-Ctarget-cpu=x86-64-v3","-Clinker="+cc,HERE/"measure.rs",
        "-L","native="+str(out),"-l","static=edit","-o",exe)
    rows=[]
    for n in (4096,65536):
        for cut in (0,n//2):
            for direction in range(3):
                for boxed in range(2):
                    fields=(n,cut,direction,boxed)
                    row=dict(n=n,cut=cut,direction=direction,boxed=boxed)
                    digests=[]
                    for arm in ["vive","rust"]:
                        stem="-".join(map(str,fields))+"-"+arm
                        raw=out/(stem+".callgrind")
                        job=subprocess.run(["valgrind","--tool=callgrind","--instr-atstart=no",
                                            "--callgrind-out-file="+str(raw),exe,arm,*map(str,fields)],
                                            text=True,capture_output=True,check=True)
                        (out/(stem+".stdout")).write_text(job.stdout);(out/(stem+".stderr")).write_text(job.stderr)
                        digests.append(int(job.stdout))
                        row[arm]=int(re.search(r"^totals: (\d+)",raw.read_text(),re.M)[1])
                    assert digests[0]==digests[1],fields
                    row["digest"]=digests[0];rows.append(row);print(row,flush=True)
    facts=dict(source=run("git","-C",HERE,"rev-parse","HEAD").strip(),rust=version,rows=rows,
               metric="Callgrind instructions inside the outer split and checked resident visits")
    (out/"qualification.json").write_text(json.dumps(facts,indent=2)+"\n")

if __name__=="__main__":
    profile(*map(Path,sys.argv[1:]))
