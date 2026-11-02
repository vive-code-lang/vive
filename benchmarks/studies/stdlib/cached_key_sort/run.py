"""Run a selected cached-key owning-suffix study with historical and shipping providers."""
import argparse
import gzip
import json
import os
import sys
import shutil
from pathlib import Path
import subprocess
import time

from products import ROOT, HERE, HISTORICAL, ISSUERS, build
from clocks import TREATMENTS, pair_clock, regrade, shipping_clock

EXTRA = ((0,0,0,0), (1,0,0,3), (7,6,1,3), (7,7,0,3))


def run(args):
    original = json.loads(gzip.decompress((HERE / "original.json.gz").read_bytes()))[args.family]
    historical = regrade(original)
    candidate, baselines = TREATMENTS[args.family]
    checked = list(dict.fromkeys([candidate, *(v for v in baselines.values() if v not in ("rust","cpp"))]))
    aliases = {original["config"]["candidate"]:candidate, **baselines}
    original_roles = {label:(v if v in ("cpp","rust") else HISTORICAL[v]+"/"+v) for label,v in aliases.items()}
    shipping_roles = [issuer+"/"+t for t in checked for issuer in ("before","after")]+["cpp","rust"]
    current_roles = ["before/current","after/current","cpp","rust"]
    wanted = []
    if "historical" in args.cohorts: wanted.extend(original_roles.values())
    if "shipping" in args.cohorts: wanted.extend(shipping_roles)
    if "current-library" in args.cohorts: wanted.extend(current_roles)
    products = {r:build(args,r) for r in dict.fromkeys(wanted)}
    checks = {}
    for role, item in products.items():
        histories = {}
        for layout, placement in item["entries"].items():
            cases = [*original["config"]["case_args"], *EXTRA]
            digests = []
            for mode, case in enumerate(cases):
                p = subprocess.check_output([placement["executable"],*map(str,case),"1"], text=True)
                digest, ns = map(int,p.split())
                if ns <= 0 or mode < 7 and digest != original["digests"][str(mode)]:
                    raise ValueError((role,layout,case,digest,ns))
                digests.append(digest)
            histories[layout] = digests
        checks[role] = histories
    if len({tuple(values) for h in checks.values() for values in h.values()}) != 1:
        raise ValueError("the complete-order clients disagree on a retained frame")
    report = dict(family=args.family,profile=args.profile,original=historical,source_roles=original_roles,
                  cpu=args.cpu,sibling=args.sibling,checked_digests=checks,
                  products={r:{**{k:v for k,v in p.items() if k!="entries"},
                               "entry_offsets":{n:e["entry_offset"] for n,e in p["entries"].items()}} for r,p in products.items()})
    if not args.prepare_only:
        if "historical" in args.cohorts:
            report["historical"] = pair_clock(args,original,products,original_roles)
        if "shipping" in args.cohorts:
            report["shipping"] = shipping_clock(args,original,products,shipping_roles)
        if "current-library" in args.cohorts:
            report["current_library"] = shipping_clock(args,original,products,current_roles)
    return report


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("family",choices=tuple(TREATMENTS))
    p.add_argument("--profile",choices=("bounded","original"),default="bounded")
    p.add_argument("--cohorts",nargs="+",choices=("historical","shipping","current-library"),default=["historical","shipping"])
    p.add_argument("--repo",type=Path,default=ROOT)
    p.add_argument("--cache",type=Path,default=ROOT/".research-cache/benchmarks/cached-key-sort")
    p.add_argument("--cc",default="clang-18")
    p.add_argument("--cxx",default="clang++-18")
    p.add_argument("--rustc",default="rustc")
    p.add_argument("--lake",default="lake")
    p.add_argument("--cpu",type=int)
    p.add_argument("--sibling",type=int)
    p.add_argument("--seed-offset",type=int,default=0,help="rotate the supplemental shipping cohort")
    p.add_argument("--prepare-only",action="store_true",help="build and check all requested complete outputs")
    for issuer in ISSUERS:
        p.add_argument("--"+issuer+"-core",type=Path)
    p.add_argument("--out","--output",type=Path)
    args=p.parse_args()
    if sys.platform != "linux":
        p.error("the original placement clocks require Linux CPU placement")
    if args.cpu is None:
        args.cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0,{args.cpu})
    if not args.prepare_only:
        os.nice(19-os.nice(0))
    if args.sibling is None:
        groups=Path(f"/sys/devices/system/cpu/cpu{args.cpu}/topology/thread_siblings_list").read_text().strip()
        partners=[int(i) for item in groups.split(",") for i in item.split("-") if int(i)!=args.cpu]
        args.sibling=partners[0] if partners else None
    if not subprocess.check_output([args.rustc,"--version"],text=True).startswith("rustc 1.88.0 "):
        if args.rustc == "rustc" and shutil.which("rustup"):
            args.rustc = subprocess.check_output(["rustup","which","--toolchain","1.88.0","rustc"],text=True).strip()
        else:
            p.error("select the original Rust 1.88.0 compiler with --rustc")
    started=time.perf_counter()
    report=run(args)
    report["process_nice"]=os.nice(0)
    report["study_seconds"]=time.perf_counter()-started
    body=json.dumps(report,indent=2)+"\n"
    if args.out:
        args.out.parent.mkdir(parents=True,exist_ok=True)
        args.out.write_text(body)
    else:
        print(body,end="")
