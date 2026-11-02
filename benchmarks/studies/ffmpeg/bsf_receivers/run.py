#!/usr/bin/env python3
"""Count the real FFmpeg receive call on the original D-10 and interframe packets."""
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
sys.path.insert(0, str(ROOT))
from benchmarks.studies.ffmpeg.bsf_receivers.build import actor_directory
CASE=ROOT/"benchmarks/cases/stdlib/primitives/std_byte_trim_end"
COHORTS={"chomp":("word","quick","selected"),"imx-local":("local","inline-budget"),"imx-linker":("linker",), "imx-providers":("direct","composed")}


def execute(cache,row,check_only):
    arm="-".join(row[k] for k in ("filter","provider","layout"))
    target=actor_directory(cache,row["origin"],row["filter"],row["provider"],row["layout"])
    packet=CASE/(row["packet"]+".packet")
    command=[target/"cost",packet]
    expected=f"{packet.stat().st_size} bytes, 32 measured calls"
    observation=subprocess.run(command,check=True,capture_output=True,text=True).stdout.strip()
    if observation!=expected:raise ValueError(arm+" produced a different packet result")
    out=dict(row)
    out["native_observation"]=observation
    out["probe"]=json.loads((target/"qualification.json").read_text())["probe"]
    if check_only:return out
    with tempfile.TemporaryDirectory(prefix="vive-bsf-receive-") as directory:
        trace=Path(directory)/"callgrind.out"
        counted=subprocess.run(["valgrind","-q","--tool=callgrind","--collect-atstart=no",
            "--callgrind-out-file="+str(trace),*command],check=True,capture_output=True,text=True)
        if counted.stdout.strip()!=expected:raise ValueError(arm+" changed its packet under Callgrind")
        total=next(int(l.split()[1]) for l in trace.read_text().splitlines() if l.startswith("totals:"))
        out.update(guest_instructions=total,guest_instructions_per_receive=total/32)
    return out


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("family",choices=tuple(COHORTS))
    ap.add_argument("--cache",type=Path,default=Path(os.environ.get("VIVE_BSF_HISTORY_CACHE",ROOT/".research-cache/bsf-history")))
    ap.add_argument("--all",action="store_true")
    ap.add_argument("--origin",choices=("git","official"))
    ap.add_argument("--packet",choices=("imx30-pal","interframe"))
    ap.add_argument("--provider",choices=("stock","prior","word","quick","selected","composed"))
    ap.add_argument("--layout",choices=("split","local","local-500","thin","full"))
    ap.add_argument("--check-only",action="store_true")
    ap.add_argument("--workers",type=int,default=1)
    ap.add_argument("--out",type=Path)
    args=ap.parse_args()
    history=json.load(gzip.open(HERE/"originals.json.gz"))
    rows=[r for r in history if r["cohort"] in COHORTS[args.family]]
    if not args.all:
        origin=args.origin or ("official" if args.family=="imx-linker" else "git")
        packet=args.packet or "imx30-pal"
        final=COHORTS[args.family][-1]
        rows=[r for r in rows if r["origin"]==origin and r["packet"]==packet and r["cohort"]==final]
        unique={}
        for r in rows:unique[(r["provider"],r["layout"])]=r
        rows=list(unique.values())
    for field in ("origin","packet","provider","layout"):
        if choice:=getattr(args,field):rows=[r for r in rows if r[field]==choice]
    if not rows:ap.error("the original cohort contains no matching observations")
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        results=list(pool.map(lambda r:execute(args.cache,r,args.check_only),rows))
    encoded=json.dumps({"family":args.family,"qualified":True,"rows":results},indent=2)+"\n"
    if args.out:
        args.out.parent.mkdir(parents=True,exist_ok=True);args.out.write_text(encoded)
    print(encoded,end="")


if __name__=="__main__":main()
