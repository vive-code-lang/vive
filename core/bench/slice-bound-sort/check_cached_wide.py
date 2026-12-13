"""Exercise every active key byte, stable duplicates, and projection or scratch refusal."""
import json
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent

def output(*args):
    return subprocess.check_output(args,text=True)

def check(issuer,out,*,prefix="cached_wide",unit="wide",entry="wide_rows"):
    out.mkdir()
    cc,rust=os.environ["CC"],os.environ["RUSTC"]
    version=output(rust,"--version").strip()
    assert version.startswith("rustc 1.88.0 ")
    src=HERE/(prefix+".vive")
    (out/(unit+".c")).write_text(output(issuer/".lake/build/bin/nativeC","export",src,entry,
                                       "vive_"+entry,"--trust-foreign-module",src))
    result={}
    for name,flags in [("release",["-O3"]),("fatal",["-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all"])]:
        build=out/name
        build.mkdir()
        obj=build/(unit+".o")
        output(cc,*flags,"-std=c11","-I",issuer/"runtime","-I",out,"-c",HERE/(prefix+"_host.c"),"-o",obj)
        output("ar","rcs",build/("lib"+unit+".a"),obj)
        link=["-Clinker="+cc]
        if name=="fatal": link+=["-Cdefault-linker-libraries=yes","-Clink-arg=-fsanitize=address,undefined","-Clink-arg=-no-pie"]
        output(rust,"--edition=2024","-O",*link,HERE/(prefix+".rs"),"-L","native="+str(build),
               "-l","static="+unit,"-o",build/"client")
        result[name]=output(build/"client",build/"report").strip()
    assert result["release"]==result["fatal"]
    assert (out/"release/report.tsv").read_bytes()==(out/"fatal/report.tsv").read_bytes()
    # A sealed compiler distribution may contain just the executable and runtime.
    revision=subprocess.run(["git","-C",issuer,"rev-parse","HEAD"],text=True,capture_output=True)
    facts=dict(source=output("git","-C",HERE,"rev-parse","HEAD").strip(),
               issuer=revision.stdout.strip() or None,
               compiler=str((issuer/".lake/build/bin/nativeC").resolve()),rust=version,results=result)
    (out/"qualification.json").write_text(json.dumps(facts,indent=2)+"\n")
    print(facts,flush=True)

if __name__=="__main__":
    check(*map(Path,sys.argv[1:]))
