"""Build the historical countdown compiler and link its unchanged vector source."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.vector_direct_edits.prepare import ISSUER, SOURCE_FILES, build_controls, extract


def candidate_source(parent, candidate):
    core = candidate / "core"
    shutil.copytree(parent/"core", core, dirs_exist_ok=True, ignore=shutil.ignore_patterns(".lake","__pycache__"))
    for overlay in (HERE/"overlay").glob("*.lean"):
        shutil.copyfile(overlay,core/"Vive/Values"/overlay.name)
    env=os.environ | {"GIT_CEILING_DIRECTORIES":str(candidate.parent)}
    subprocess.run(["git","apply",str(HERE/"overlay/native.patch")],cwd=candidate,env=env,check=True)


def native_c(core, lake):
    binary=core/".lake/build/bin/nativeC"
    if not binary.is_file():
        subprocess.run([lake,"build","nativeC"],cwd=core,check=True)
    return binary


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo",type=Path,default=ROOT)
    p.add_argument("--products",type=Path,default=ROOT/".research-cache/benchmarks/vector-countdown")
    p.add_argument("--parent-sources",type=Path,help="reuse the already staged public 941042fba sources")
    p.add_argument("--controls",type=Path,default=ROOT/".research-cache/benchmarks/vector-direct-edits")
    p.add_argument("--cc",default=shutil.which(os.environ.get("CC","clang")))
    p.add_argument("--rustc",default="rustc")
    p.add_argument("--lake",default="lake")
    p.add_argument("--stage-only",action="store_true")
    a=p.parse_args()
    out=a.products.resolve();out.mkdir(parents=True,exist_ok=True)
    parent=(a.parent_sources or out/"parent-source").resolve()
    if a.parent_sources is None:
        parent.mkdir(parents=True,exist_ok=True)
        extract(a.repo.resolve(),ISSUER,SOURCE_FILES,parent)
    candidate=out/"candidate-source"
    candidate_source(parent,candidate)
    if a.stage_only:
        print(candidate)
        return
    controls=a.controls.resolve()
    if not (controls/"clients.json").is_file():
        build_controls(parent,controls,native_c(parent/"core",a.lake),a.cc,a.rustc)
    base=json.loads((controls/"clients.json").read_text())
    core=candidate/"core";native=native_c(core,a.lake);commands=[];programs={}
    for kind in ("ordered_edits","swap_edits"):
        target=out/kind;target.mkdir(exist_ok=True)
        generated=target/"candidate.c"
        export=[str(native),"export",str(core/"bench/vector-shifts"/(kind+".vive")),kind+"_run","vive_"+kind]
        with generated.open("wb") as f:subprocess.run(export,stdout=f,check=True)
        exe=target/"candidate"
        link=[a.cc,"-O2","-std=c11","-DVIVE_OBSERVE=0","-I",str(core/"runtime"),"-DKERNEL=vive_"+kind,
              str(core/"bench/owned-vector/driver.c"),str(generated),"-o",str(exe)]
        subprocess.run(link,check=True)
        programs[kind]={"candidate":str(exe),"parent":base[kind]["parent"],"rust":base[kind]["rust"]}
        commands.append(dict(kind=kind,export=export,link=link))
    (out/"clients.json").write_text(json.dumps(programs,indent=2)+"\n")
    receipt=dict(parent_issuer=ISSUER,candidate_overlay=json.loads((HERE/"history.json").read_text())["changed_compiler_paths"],
                 shared_control_build=json.loads((controls/"build.json").read_text()),candidate_commands=commands)
    (out/"build.json").write_text(json.dumps(receipt,indent=2)+"\n")


if __name__=="__main__":
    main()
