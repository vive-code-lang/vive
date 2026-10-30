"""Count instructions during splice open, removed-item traversal and finish."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def output(*args):
    return subprocess.check_output(args, text=True)


def profile(issuer, out):
    out.mkdir()
    cc, rustc = os.environ["CC"], os.environ["RUSTC"]
    version = output(rustc, "--version").strip()
    assert version.startswith("rustc 1.88.0 ")
    src = HERE / "measure.vive"
    unit = out / "splice.c"
    unit.write_text(output(issuer / ".lake/build/bin/nativeC", "export", src, "splice_words",
                           "vive_splice_words", "--trust-foreign-module", src))
    for name, source in [("splice", unit), ("marker", HERE / "marker.c")]:
        output(cc, "-O3", "-march=x86-64-v3", "-std=c11", "-I", issuer / "runtime", "-c",
               source, "-o", out / (name + ".o"))
    output("ar", "rcs", out / "libsplice.a", out / "splice.o", out / "marker.o")
    client = out / "client"
    output(rustc, "--edition=2024", "-O", "-Ctarget-cpu=x86-64-v3", "-Clinker="+cc,
           HERE / "measure.rs", "-L", "native="+str(out), "-l", "static=splice", "-o", client)
    rows = []
    for n in (4096, 65536):
        mid, quarter = n//2, n//4
        cases = [
            ("front-one", 0, 1, 1), ("middle-one", mid, mid+1, 1),
            ("back-one", n-1, n, 1), ("remove-middle", quarter, mid, 1),
            ("grow-middle", mid, mid+1, quarter), ("equal-half", quarter, n-quarter, mid),
            ("insert-middle", mid, mid, quarter), ("remove-suffix", n-quarter, n, 0),
            ("replace-all", 0, n, n),
        ]
        for shape, lo, hi, added in cases:
            row = dict(n=n, shape=shape, first=lo, stop=hi, added=added)
            for arm in ("vive", "rust"):
                stem = f"{n}-{shape}-{arm}"
                raw = out / (stem + ".callgrind")
                job = subprocess.run(["valgrind", "--tool=callgrind", "--instr-atstart=no",
                                     "--callgrind-out-file="+str(raw), client, arm, str(n),
                                     str(lo), str(hi), str(added)], capture_output=True, text=True, check=True)
                (out / (stem+".stdout")).write_text(job.stdout)
                (out / (stem+".stderr")).write_text(job.stderr)
                row[arm] = int(re.search(r"^totals: (\d+)", raw.read_text(), re.M)[1])
                if arm == "vive":
                    row["digest"] = int(job.stdout)
                else:
                    assert row["digest"] == int(job.stdout), row
            rows.append(row)
            print(row, flush=True)
    facts = dict(source=output("git", "-C", HERE, "rev-parse", "HEAD").strip(),
                 issuer=output("git", "-C", issuer, "rev-parse", "HEAD").strip(), rust=version,
                 metric="Callgrind instructions during open, removed word fold and finish", rows=rows)
    (out/"qualification.json").write_text(json.dumps(facts, indent=2)+"\n")


if __name__ == "__main__":
    profile(*map(Path, sys.argv[1:]))
