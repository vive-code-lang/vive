"""Count the outer split and resident edits between the caller's original marks."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from products import HERE, ROOT, SOURCES, build


def selection(family, original, full):
    for role, spec in SOURCES.items():
        private = "private_handler" in spec
        if (family == "private") != private:
            continue
        for row in original[role]:
            if full or (private and row["n"] == 65536 and row["cut"] and row["direction"] in (1, 2)) or (
                not private and role == "selected" and row["n"] == 4096 and row["cut"] == 0
            ):
                yield role, row


def measure(job):
    role, client, row, arm, folder = job
    args = [str(row[k]) for k in ("n", "cut", "direction", "boxed")]
    name = "-".join((role, *args, arm))
    raw = folder / (name + ".callgrind")
    proc = subprocess.run(["valgrind", "--tool=callgrind", "--instr-atstart=no",
                           "--callgrind-out-file=" + str(raw), client, arm, *args],
                          capture_output=True, check=True)
    (folder / (name + ".stdout")).write_bytes(proc.stdout)
    (folder / (name + ".stderr")).write_bytes(proc.stderr)
    digest = int(proc.stdout)
    total = int(re.search(rb"^totals: (\d+)", raw.read_bytes(), re.MULTILINE)[1])
    if digest != row["digest"] or total <= 0:
        raise ValueError(f"{name} changed the complete vector digest or returned an empty mark")
    return dict(role=role, arm=arm, **{k: row[k] for k in ("n", "cut", "direction", "boxed")},
                digest=digest, instructions=total, original_instructions=row[arm])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("family", choices=("visits", "private"))
    p.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_SLICE_EDIT_VISITS", ROOT / ".research-cache/benchmarks/slice-edit-visits")))
    p.add_argument("--full", action="store_true", help="every recorded marked shape and source treatment")
    p.add_argument("--prepare-only", action="store_true")
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--cc", default=os.environ.get("CC", "clang"))
    p.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    p.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    p.add_argument("--output", type=Path)
    a = p.parse_args()
    rust = subprocess.check_output([a.rustc, "--version"], text=True).strip()
    if not rust.startswith("rustc 1.88.0 "):
        p.error("the original Rust control requires rustc 1.88.0")
    original = json.loads(gzip.decompress((HERE / "original.json.gz").read_bytes()))
    rows = list(selection(a.family, original, a.full))
    cache = a.cache.resolve()
    clients = {role: build(cache, role, a.cc, a.rustc, a.lake) for role in dict.fromkeys(role for role, _ in rows)}
    if a.prepare_only:
        print(f"prepared {len(clients)} original resident-visit clients")
        return
    folder = cache / "observations" / (a.family + "-" + str(time.time_ns()))
    folder.mkdir(parents=True)
    jobs = [(role, clients[role], row, arm, folder) for role, row in rows for arm in ("vive", "rust") if arm in row]
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        samples = list(pool.map(measure, jobs))
    report = dict(family=a.family, full=a.full, rustc=rust,
                  clang=subprocess.check_output([a.cc, "--version"], text=True).splitlines()[0],
                  valgrind=subprocess.check_output(["valgrind", "--version"], text=True).strip(),
                  metric="guest instructions between the original resident-visit marks", samples=samples)
    path = a.output or folder / "qualification.json"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(report, indent=2) + "\n")
    identical = sum(x["instructions"] == x["original_instructions"] for x in samples)
    print(f"{len(samples)} complete digests and positive marked instruction counts, {identical} equal to the original")


if __name__ == "__main__":
    main()
