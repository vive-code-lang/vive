"""Count the original marked IntoIter exports separately from physical clocks."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[4]))
from benchmarks.studies.stdlib.btree_split_routing.prepare import LAYOUTS, ROLES, build, options, product
from benchmarks.studies.stdlib.btree_split_routing.run import original


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    options(parser)
    parser.add_argument("--profiles", type=Path, required=True, help="destination for the measured Callgrind profiles")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--all", action="store_true", help="map and set modes 0/3/5 at the original 4,096 keys")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if args.cpu is not None:
        os.sched_setaffinity(0,{args.cpu})
    args.profiles.mkdir(parents=True, exist_ok=True)
    data, cases, gold, _ = original(args)
    roles = (*ROLES["historical"],"rust") if args.comparison == "historical" else ROLES[args.comparison]
    cases = [c for c in cases if c[0].endswith("_into") and c[1]==4096] if args.all else [("set_into",4096,0)]
    archived = {(r["role"], r["kind"], r["mode"]): {k:r[k] for k in ("Ir","Bc","Bcm","Bi","Bim")}
                for r in data["events"]}
    result = []
    for role in roles:
        for kind, n, mode in cases:
            build(args, role, kind)
            symbol = ("run_" if role in ("cpp","rust") else "vive_") + kind
            exe = product(args, role, kind, LAYOUTS[0])
            path = args.profiles / f"{role}-{kind}-{mode}.callgrind"
            result_proc = subprocess.run(["valgrind", "--tool=callgrind", "--collect-atstart=no",
                                         "--toggle-collect="+symbol, "--branch-sim=yes", "--dump-instr=yes",
                                         "--callgrind-out-file="+str(path), exe, str(n), str(mode), "1"],
                                        text=True,capture_output=True,check=True)
            if int(result_proc.stdout.split()[0]) != gold[kind,n,mode]:
                raise ValueError(f"marked {role} witness differs for {kind,n,mode}")
            lines = path.read_text().splitlines()
            events = next(line for line in lines if line.startswith("events:")).split()[1:]
            counts = next(line for line in lines if line.startswith("summary:")).split()[1:]
            result.append(dict(role=role,kind=kind,n=n,mode=mode,events=dict(zip(events,map(int,counts))),
                               original=archived.get((role,kind,mode)),witness=gold[kind,n,mode]))
    record = dict(comparison=args.comparison,counts=result)
    if args.out:
        args.out.parent.mkdir(parents=True,exist_ok=True)
        args.out.write_text(json.dumps(record,indent=2)+"\n")
    print(json.dumps(record))


if __name__ == "__main__":
    main()
