"""Measure rank selection or stable sorting, using stock Rust and the checked owning provider."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess

from check_words import CORE, HERE, run


def profile(issued, out, operation="select"):
    out.mkdir()
    cc, rust = os.environ["CC"], os.environ["RUSTC"]
    version = run([rust, "--version"]).strip()
    assert version.startswith("rustc 1.88.0 ")
    obj = out/"meter.o"
    run([cc, "-O3", "-c", HERE/"select_meter.c", "-o", obj])
    client = out/"client"
    env = dict(os.environ, VIVE_HOST_OWNED_API=str(issued/"api.rs"))
    sorting = operation != "select"
    source = HERE/("stable_meter.rs" if sorting else "select_meter.rs")
    subprocess.run([rust, "--edition=2024", "-O", "-Ctarget-cpu=x86-64-v3", "-Clinker="+cc,
                    source, "-L", "native="+str(issued/"release"), "-l", "static=vive_host_owned",
                    "-Clink-arg="+str(obj), "-o", client], env=env, check=True)
    rows = []
    for n in (4096, 65536):
        for shape in range(6):
            cuts = (0, n//2) if shape == 3 else (0,)
            for cut in cuts:
                positions = (0, 1) if sorting else (0, (n-cut)//2, n-cut-1)
                for position in positions:
                    row = dict(n=n, shape=shape, cut=cut)
                    row["reverse" if sorting else "rank"] = position
                    answers = []
                    for arm in ("rust", "vive"):
                        stem = f"{n}-{shape}-{cut}-{position}-{arm}"
                        data = out/(stem+".callgrind")
                        result = subprocess.run(["valgrind", "--tool=callgrind", "--instr-atstart=no",
                                                 "--callgrind-out-file="+str(data), client, arm,
                                                 *map(str, (n, cut, shape, position)),
                                                 *(["cached"] if operation == "cached_key" else [])], capture_output=True, text=True)
                        (out/(stem+".stderr")).write_text(result.stderr)
                        (out/(stem+".stdout")).write_text(result.stdout)
                        result.check_returncode()
                        answers.append(int(result.stdout.strip()))
                        row[arm] = int(re.search(r"^totals: (\d+)", data.read_text(), re.M)[1])
                    assert answers[0] == answers[1]
                    row["digest" if sorting else "pivot"] = answers[0]
                    rows.append(row)
                    print(row, flush=True)
    facts = dict(source=run(["git","-C",CORE,"rev-parse","HEAD"]).strip(),
                 issuer_source=json.loads((issued/"qualification.json").read_text())["source"],
                 rust=version, operation=operation,
                 metric="Callgrind instructions across the public owning call", rows=rows)
    (out/"qualification.json").write_text(json.dumps(facts, indent=2)+"\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--issued", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    mode=p.add_mutually_exclusive_group()
    mode.add_argument("--stable", action="store_const", const="stable_sort", dest="operation")
    mode.add_argument("--cached", action="store_const", const="cached_key", dest="operation")
    p.set_defaults(operation="select")
    args = p.parse_args()
    profile(args.issued, args.out, args.operation)
