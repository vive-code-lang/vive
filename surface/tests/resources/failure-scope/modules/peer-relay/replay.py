"""Recheck the supplied Surface sources and run the generated Core against live descriptors."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

p=argparse.ArgumentParser(description=__doc__)
p.add_argument("--checkout",type=Path,required=True)
p.add_argument("--artifacts",type=Path,required=True)
p.add_argument("--normal",action="store_true",help="use the default loader in a candidate that enables these imports")
args=p.parse_args()
repo=args.checkout.resolve();target=args.artifacts.resolve();target.mkdir(parents=True,exist_ok=True)
packet=Path(__file__).resolve().parent
sys.path.insert(0,str(repo))
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Diagnostic
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared
core=repo/"core";bin=core/".lake/build/bin"
env=dict(os.environ,VIVE_STDLIB=str(core/"std"),ASAN_OPTIONS="detect_leaks=1",UBSAN_OPTIONS="halt_on_error=1")
def run(cmd,**kwargs):
    print("+"," ".join(str(x) for x in cmd),flush=True)
    return subprocess.run(cmd,env=env,check=True,capture_output=True,text=True,**kwargs).stdout
provider=repo/"surface/tests/resources/stored-choice/lossless/provider.vive"
interface=json.loads(run([bin/"declarations",provider]))
for case in ["live-through-alias","conditional-live-through-alias","close-before-alias"]:
    entry=packet/"sources"/case/"entry.vive"
    try:
        checked=load(entry,CoreLibrary(provider,interface,target),**({} if args.normal else {"experimental_module_failure_scopes":True}))
    except Diagnostic as e:
        if case=="close-before-alias" or e.code!="S_RESOURCE" or "acquiring another owner" not in e.message: raise
        print(case,e.code,e.message)
        continue
    assert case=="close-before-alias",case
    (target/"held.vive").write_text(emit_shared(checked,"held")[0])
run([bin/"vive","check",target/"held.vive"])
result=run([bin/"nativeC","export",target/"held.vive","surface_export","vive_observe",
            "--trust-foreign-module",core/"bench/resource/escaping-choice/handles.vive",
            "--trust-foreign-module",provider])
(target/"generated.c").write_text(result)
inputs=(packet/"inputs.txt").read_text()
for mode,cc,flags in [("clang","clang-18",["-O3","-flto","-fuse-ld=gold"]),
                       ("gcc","gcc",["-O1","-g","-no-pie","-fsanitize=address,undefined"])]:
    exe=target/(mode+"-three")
    run([cc,*flags,"-DCHOICE_MAX_BLOCKS=3","-I",core/"runtime","-I",core/"bench/resource/escaping-choice",
         "-I",target,packet/"host.c",packet/"provider-three.c","-o",exe])
    result=run([exe],input=inputs)
    (target/(mode+"-physical.log")).write_text(result)
    assert result==(packet/"observed"/(mode+"-physical.log")).read_text(),mode
    print(mode,len(result.splitlines()),"histories matched",flush=True)
