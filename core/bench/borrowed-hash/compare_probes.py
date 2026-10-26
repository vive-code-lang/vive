"""Compare borrowed reads and write-heavy HashMap lifecycles with a previous Vive build."""
import argparse
import csv
from datetime import datetime, timezone
from functools import cache
from importlib import import_module
import json
import os
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path.insert(0, str(CORE))
from bench.algorithms.measure import build, measure, run
from bench.borrowed_lookup.oracle import digest as read_digest
from bench.lifecycles import verify

writes = import_module("bench.owned-collections.oracle")
ARMS = ("vive", "rust", "cpp", "previous")
WORKLOADS = (("borrowed_map", HERE, "controls", range(4)),
             ("map", HERE.parent / "owned-collections", "collections", range(2)))


@cache
def digest(kind, n, mode):
    return writes.digest(kind, n) if kind == "map" else read_digest(kind, n, mode)


def payload_count(kind, n):
    return writes.expected_payloads(kind, n) if kind == "map" else 3 * n


def build_previous(out, core, here, kind, flags):
    source = core / here.relative_to(CORE) / f"{kind}.vive"
    symbol = f"vive_{kind}"
    unit = out / "previous.c"
    unit.write_text(run(core / ".lake/build/bin/nativeC", "export", source, f"{kind}_run", symbol).stdout)
    cc = os.environ.get("CC", "clang")
    obj = out / "previous.o"
    run(cc, *flags, "-std=c11", "-DVIVE_OBSERVE=0", "-I", core / "runtime", "-c", unit, "-o", obj)
    for suffix in ("", "-audit"):
        audit = [out / "audit.o"] if suffix else []
        run(cc, out / f"{kind}-vive{suffix}-clock.o", *audit, obj, "-pthread", "-lm", "-ldl",
            "-o", out / f"{kind}-previous{suffix}")


def main(args):
    out = args.out.resolve()
    bins = CORE / ".lake/build/bin"
    started = datetime.now(timezone.utc).isoformat()
    cases, rows = [], []
    for kind, source, controls, modes in WORKLOADS:
        sub = out / kind
        sub.mkdir(parents=True, exist_ok=True)
        env = build(sub, bins, source, (kind,), controls=controls)
        build_previous(sub, args.previous_core.resolve(), source, kind, env["c_flags"])
        cohort = [(kind, mode) for mode in modes]
        verify(sub, bins, source, cohort, digest, payload_count, apps=ARMS)
        with (sub / "allocations.tsv").open() as f:
            rows.extend(csv.DictReader(f, delimiter="\t"))
        for app in ARMS:
            name = f"{kind}-{app}"
            shutil.copy2(sub / name, out / name)
        cases.extend(cohort)
    with (out / "allocations.tsv").open("w") as f:
        writer = csv.DictWriter(f, rows[0].keys(), delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print(f"{len(rows)} allocation audits and all reference/native digests passed.", flush=True)
    if args.cpu is not None:
        model = next(line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
                     if line.startswith("model name"))
        env.update(cpu=args.cpu, cpu_model=model, blocks=24, repeats=4)
        measure(out, args.cpu, cases, digest, repeats=4, apps=ARMS)
    env.update(source_revision=args.source_revision, previous_revision=args.previous_revision,
               run_start_utc=started, run_end_utc=datetime.now(timezone.utc).isoformat())
    (out / "environment.json").write_text(json.dumps(env, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--previous-core", type=Path, required=True)
    parser.add_argument("--previous-revision", required=True)
    parser.add_argument("--source-revision", required=True)
    parser.add_argument("--cpu", type=int)
    main(parser.parse_args())
