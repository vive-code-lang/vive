#!/usr/bin/env python3
"""Reissue the six original whole-compiler byte-view proof experiments."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
sys.path.insert(0,str(ROOT))
from benchmarks.source_patches import apply_patch, source_cache
from benchmarks.studies.stdlib.byte_suffix.run import CORE_FILES, checkout

STOCK="fc58e3d21f1be14a13f09a48ee2dd434ccea2bb8"
FIRST="9812a2ace12f8bc37014872fdc40bd2741be50cc"
FINAL="517a05250f1f3779d46522d27686214200ab21b5"
SUFFIX="76214966ac4566c55145164aafaa5385279377aa"
CASES={
    "byte_trim_end":("suffix","core/std/byte_search.vive"),
    "byte_find":("suffix","core/std/byte_search.vive"),
    "bsf_chomp":("suffix","ports/ffmpeg/bsf/packet.vive"),
    "valid_utf8":("clients","ports/defradb/bootstrap_typed_fields/utf8.vive"),
    "mkv_packet":("clients","ports/ffmpeg/matroska/packet.vive"),
    "document_genesis":("clients","ports/defradb/genesis_block/create.vive"),
}


def command(*args,**opts):
    return subprocess.run(list(map(str,args)),check=True,**opts)


def stage(repo,cache):
    for arm,pin in (("stock",STOCK),("first",STOCK),("final",FINAL)):
        dest=cache/"issuers"/arm
        checkout(repo,pin,["core/"+n for n in CORE_FILES],dest)
        if arm=="first" and not (dest/"first-revision").exists():
            apply_patch(dest, HERE / "first-proof.patch")
            (dest/"first-revision").write_text(FIRST+"\n")
    checkout(repo,SUFFIX,["core/std","ports/ffmpeg/bsf/packet.vive"],cache/"inputs/suffix")
    dest=cache/"inputs/clients"
    if not (dest/"source-revision").is_file():
        paths=command("git","-C",repo,"ls-tree","-r","--name-only",STOCK,"core/std","ports/defradb",
                      "ports/ffmpeg",capture_output=True,text=True).stdout.splitlines()
        checkout(repo,STOCK,[n for n in paths if n.endswith(".vive")],dest)


def prepare(args):
    stage(args.repo,args.cache)
    for arm in ("stock","first","final"):
        core=args.cache/"issuers"/arm/"core"
        command(args.lake,"build","nativeC",cwd=core)


def measure(args,case,treatment):
    tree,source=CASES[case]
    root=args.cache/"inputs"/tree
    env=os.environ|{"LEAN_NUM_THREADS":"1","VIVE_STDLIB":str(root/"core/std")}
    reports=[]
    products={}
    with tempfile.TemporaryDirectory(prefix="vive-view-export-") as scratch:
        work=Path(scratch);alias=work/"nativeC";trace=work/"callgrind.out"
        for arm in ("stock",treatment,treatment,"stock"):
            core=args.cache/"issuers"/arm/"core"
            alias.unlink(missing_ok=True);alias.symlink_to(core/".lake/build/bin/nativeC")
            out=command("valgrind","-q","--tool=callgrind","--callgrind-out-file="+str(trace),
                        alias,"export",root/source,case,"vive_"+case,env=env,capture_output=True)
            total=next(int(l.split()[1]) for l in trace.read_text().splitlines() if l.startswith("totals:"))
            obj = work / "export.o"
            runtime = args.cache / "issuers/final/core/runtime"
            command(args.cc, "-O3", "-fPIC", "-std=c11", "-I", runtime,
                    "-c", "-x", "c", "-", "-o", obj, input=out.stdout)
            product=(out.stdout,obj.read_bytes())
            if arm in products and products[arm]!=product:
                raise ValueError("repeated export changed its C or object: "+case+"/"+arm)
            products[arm]=product
            reports.append({"arm":arm,"guest_instructions":total,"c_bytes":len(product[0]),"object_bytes":len(product[1])})
        old=products["stock"];new=products[treatment]
        expected=json.load(gzip.open(HERE/"originals.json.gz"))[treatment][case]
        if (old[0]==new[0])!=expected["same_c"] or (old[1]==new[1])!=expected["same_clang_object"]:
            raise ValueError("the original treatment's emitted C or object equality changed for "+case)
        if args.artifacts:
            for arm,(text,obj) in products.items():
                d=args.artifacts/treatment/case;d.mkdir(parents=True,exist_ok=True)
                (d/(arm+".c")).write_bytes(text);(d/(arm+".o")).write_bytes(obj)
        return {"case":case,"treatment":treatment,"same_c":old[0]==new[0],"same_object":old[1]==new[1],"rows":reports}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("action",choices=("stage","prepare","run"))
    ap.add_argument("--repo",type=Path,default=ROOT)
    ap.add_argument("--cache",type=Path,default=Path(os.environ.get("VIVE_BYTE_EXPORT_CACHE",ROOT/".research-cache/byte-view-exports")))
    ap.add_argument("--case",choices=tuple(CASES),action="append")
    ap.add_argument("--treatment",choices=("first","final"),action="append")
    ap.add_argument("--all",action="store_true")
    ap.add_argument("--workers",type=int,default=1)
    ap.add_argument("--lake",default="lake")
    ap.add_argument("--cc",default="clang-18")
    ap.add_argument("--artifacts",type=Path)
    ap.add_argument("--out",type=Path)
    args=ap.parse_args();args.cache=args.cache.resolve()
    args.cache = source_cache(args.cache, "byte-view", [(args.cache / "issuers/first", HERE / "first-proof.patch")])
    if args.action=="stage":stage(args.repo,args.cache);return
    if args.action=="prepare":prepare(args);return
    cases=args.case or (tuple(CASES) if args.all else ("byte_trim_end",))
    treatments=args.treatment or (("first","final") if args.all else ("final",))
    cells=[(case,t) for t in treatments for case in cases]
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        results=list(pool.map(lambda c:measure(args,*c),cells))
    encoded=json.dumps({"issuers":{"stock":STOCK,"first":FIRST,"final":FINAL},
        "qualified":True,"cells":results},indent=2)+"\n"
    if args.out:
        args.out.parent.mkdir(parents=True,exist_ok=True);args.out.write_text(encoded)
    print(encoded,end="")


if __name__=="__main__":main()
