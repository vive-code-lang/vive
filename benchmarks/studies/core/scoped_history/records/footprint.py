#!/usr/bin/env python3
"""Measure fresh Core exports and native text for the five original record cost workloads."""
import argparse
import json
from pathlib import Path
import platform
import random
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.core.optimizer.probe import collect, text_bytes
from benchmarks.studies.core.scoped_history.records.prepare import historical_runtime


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache",type=Path,default=ROOT/".research-cache/benchmarks/core-record-history")
    p.add_argument("--before-core",type=Path)
    p.add_argument("--after-core",type=Path)
    p.add_argument("--historical-before",type=Path,help="optional original d556 nativeC executable")
    p.add_argument("--historical-after",type=Path,help="optional original 282bc nativeC executable")
    p.add_argument("--cc",action="append",help="C compilers for the text inventory; defaults to clang")
    p.add_argument("--rounds",type=int,default=3)
    p.add_argument("--original",action="store_true",help="repeat the 23 original paired export blocks")
    p.add_argument("--seed",type=int,default=97019)
    p.add_argument("--artifacts",type=Path,help="retain the exact emitted units and compiler-specific objects")
    p.add_argument("--out",type=Path)
    args=p.parse_args()
    sources={"links":("vector_records.vive","complete_links"),"field":("vector_records.vive","link_fields")}
    sources.update({f"row-{n}":(f"row{n}.vive","inspect") for n in (8,32,96)})
    saved=args.cache/"issuer-paths.json"
    defaults=json.loads(saved.read_text()) if saved.is_file() else {}
    cores={k:Path(v).resolve() for k in ("before","after")
           if (v:=getattr(args,k+"_core") or defaults.get(k) or (ROOT/"core" if k=="after" else None))}
    if args.historical_before or args.historical_after:
        if "before" not in cores:p.error("historical issuers need --before-core for their runtime header")
    issuers={k:(v/".lake/build/bin/nativeC",v) for k,v in cores.items()}
    if args.historical_before:issuers["prior"]=(args.historical_before.resolve(),cores["before"])
    if args.historical_after:issuers["certified"]=(args.historical_after.resolve(),cores["before"])
    compilers=args.cc or ["clang"]
    rounds=23 if args.original else args.rounds
    rows=[];products={}
    rng=random.Random(args.seed)
    with tempfile.TemporaryDirectory(prefix="vive-record-exports-") as temp:
        scratch=(args.artifacts or Path(temp)).resolve()
        scratch.mkdir(parents=True,exist_ok=True)
        for role,(_,core) in issuers.items():
            folder=scratch/role;folder.mkdir(exist_ok=True)
            legacy="import storage" in (core/"std/bit_reader_le.vive").read_text().splitlines()
            for case,(file,_) in sources.items():
                text=(HERE/"source"/file).read_text().removeprefix("import storage\n")
                (folder/(case+".vive")).write_text(("import storage\n" if legacy else "")+text)
        for block in range(rounds):
            order=list(sources);rng.shuffle(order)
            for case in order:
                roles=list(issuers);rng.shuffle(roles)
                for role in roles:
                    exe,core=issuers[role];folder=scratch/role;dest=folder/(case+".c")
                    stats=collect([exe,"export",folder/(case+".vive"),sources[case][1],"vive_subject"],core,dest,True)
                    rows.append({"block":block,"arm":role,"case":case,**stats})
        original_header = historical_runtime(scratch, cores["before"]) if any(k in issuers for k in ("prior","certified")) else None
        for role,(_,core) in issuers.items():
            header = original_header if role in ("prior","certified") else core/"runtime"
            products[role]={}
            for case in sources:
                folder=scratch/role;src=folder/(case+".c")
                sizes={}
                for cc in compilers:
                    obj=folder/(case+"-"+Path(cc).name+".o")
                    subprocess.run([cc,"-std=c11","-O3","-ffunction-sections","-I",header,"-c",src,"-o",obj],check=True)
                    sizes[cc]=text_bytes(obj)
                products[role][case]={"emitted_bytes":src.stat().st_size,"text_bytes":sizes}
    report={"platform":platform.platform(),"seed":args.seed,"rounds":rounds,"rows":rows,"products":products}
    if args.out:args.out.write_text(json.dumps(report,separators=(",",":"))+"\n")
    print(len(rows),"fresh exports,",len(issuers)*len(sources)*len(compilers),"object text measurements")


if __name__=="__main__":
    main()
