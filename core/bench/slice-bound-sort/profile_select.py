"""Measure only rank selection, using stock Rust and the checked owning provider."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess

from check_words import CORE, HERE, run


def profile(issued, out):
    out.mkdir()
    cc, rust = os.environ["CC"], os.environ["RUSTC"]
    version = run([rust, "--version"]).strip()
    assert version.startswith("rustc 1.88.0 ")
    obj = out/"meter.o"
    run([cc, "-O3", "-c", HERE/"select_meter.c", "-o", obj])
    client = out/"client"
    env = dict(os.environ, VIVE_HOST_OWNED_API=str(issued/"api.rs"))
    subprocess.run([rust, "--edition=2024", "-O", "-Ctarget-cpu=x86-64-v3", "-Clinker="+cc,
                    HERE/"select_meter.rs", "-L", "native="+str(issued/"release"), "-l", "static=vive_host_owned",
                    "-Clink-arg="+str(obj), "-o", client], env=env, check=True)
    rows = []
    for n in (4096, 65536):
        for shape in range(6):
            cuts = (0, n//2) if shape == 3 else (0,)
            for cut in cuts:
                for rank in (0, (n-cut)//2, n-cut-1):
                    row = dict(n=n, shape=shape, cut=cut, rank=rank)
                    pivots = []
                    for arm in ("rust", "vive"):
                        stem = f"{n}-{shape}-{cut}-{rank}-{arm}"
                        data = out/(stem+".callgrind")
                        result = subprocess.run(["valgrind", "--tool=callgrind", "--instr-atstart=no",
                                                 "--callgrind-out-file="+str(data), client, arm,
                                                 *map(str, (n, cut, shape, rank))], capture_output=True, text=True)
                        (out/(stem+".stderr")).write_text(result.stderr)
                        (out/(stem+".stdout")).write_text(result.stdout)
                        result.check_returncode()
                        pivots.append(int(result.stdout.strip()))
                        row[arm] = int(re.search(r"^totals: (\d+)", data.read_text(), re.M)[1])
                    assert pivots[0] == pivots[1]
                    row["pivot"] = pivots[0]
                    rows.append(row)
                    print(row, flush=True)
    facts = dict(source=run(["git","-C",CORE,"rev-parse","HEAD"]).strip(),
                 issuer_source=json.loads((issued/"qualification.json").read_text())["source"],
                 rust=version, metric="Callgrind instructions across the public selection call", rows=rows)
    (out/"qualification.json").write_text(json.dumps(facts, indent=2)+"\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--issued", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    profile(args.issued, args.out)
