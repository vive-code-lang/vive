"""Exercise every active key byte, stable duplicates, and projection or scratch refusal."""
import json
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent

def output(*args):
    return subprocess.check_output(args,text=True)

def check(issuer,out):
    out.mkdir()
    cc,rust=os.environ["CC"],os.environ["RUSTC"]
    version=output(rust,"--version").strip()
    assert version.startswith("rustc 1.88.0 ")
    src=HERE/"cached_wide.vive"
    (out/"wide.c").write_text(output(issuer/".lake/build/bin/nativeC","export",src,"wide_rows",
                                     "vive_wide_rows","--trust-foreign-module",src))
    result={}
    for name,flags in [("release",["-O3"]),("fatal",["-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all"])]:
        build=out/name
        build.mkdir()
        obj=build/"wide.o"
        output(cc,*flags,"-std=c11","-I",issuer/"runtime","-I",out,"-c",HERE/"cached_wide_host.c","-o",obj)
        output("ar","rcs",build/"libwide.a",obj)
        link=["-Clinker="+cc]
        if name=="fatal": link+=["-Clink-arg=-fsanitize=address,undefined","-Clink-arg=-no-pie"]
        output(rust,"--edition=2024","-O",*link,HERE/"cached_wide.rs","-L","native="+str(build),
               "-l","static=wide","-o",build/"client")
        result[name]=output(build/"client",build/"report").strip()
    assert result["release"]==result["fatal"]
    assert (out/"release/report.tsv").read_bytes()==(out/"fatal/report.tsv").read_bytes()
    facts=dict(source=output("git","-C",HERE,"rev-parse","HEAD").strip(),
               issuer=output("git","-C",issuer,"rev-parse","HEAD").strip(),rust=version,results=result)
    (out/"qualification.json").write_text(json.dumps(facts,indent=2)+"\n")
    print(facts,flush=True)

if __name__=="__main__":
    check(*map(Path,sys.argv[1:]))
