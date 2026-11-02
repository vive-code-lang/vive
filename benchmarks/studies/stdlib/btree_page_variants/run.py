"""Replay the retained B-tree page and recursive-map Callgrind intervals."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prepare import build, options, originals


def geometry(row):
    n, cut, shape, *_ = map(int, row["stdin"].split())
    return n, cut, shape, row["whole"]


def observe(row, executable, directory):
    raw = directory / (row["name"] + ".callgrind")
    flags = ["--cache-sim=yes", "--branch-sim=yes", *row["cache_model"]] if "cache_model" in row else []
    argv = ["valgrind", "--tool=callgrind", "--instr-atstart=no", *flags,
            "--callgrind-out-file=" + str(raw), str(executable)]
    env = os.environ.copy()
    if row["whole"]:
        env["VIVE_PROFILE_WHOLE"] = "1"
    else:
        env.pop("VIVE_PROFILE_WHOLE", None)
    proc = subprocess.run(argv, input=row["stdin"], capture_output=True, text=True, env=env, check=True)
    raw.with_suffix(".stdout").write_text(proc.stdout)
    raw.with_suffix(".stderr").write_text(proc.stderr)
    if proc.stdout != row["stdout"]:
        raise ValueError(f"{row['name']} produced {proc.stdout!r}, expected {row['stdout']!r}")
    lines = raw.read_text().splitlines()
    events = next(s.split()[1:] for s in lines if s.startswith("events:"))
    totals = next(list(map(int, s.split()[1:])) for s in lines if s.startswith("totals:"))
    if events != row["event_names"]:
        raise ValueError(f"unexpected Callgrind events in {row['name']}: {events}")
    return dict(name=row["name"], actor=row["actor"], program=row["program"], whole=row["whole"],
                stdin=row["stdin"], stdout=proc.stdout, event_names=events, events=dict(zip(events, totals)),
                original_events=row["events"], argv=argv)


def main():
    history = originals()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", choices=history)
    options(parser)
    parser.add_argument("--full", action="store_true", help="repeat all originally executed children")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--raw", type=Path)
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    rows = history[args.profile]["rows"]
    if not args.full:
        first = min(geometry(r) for r in rows)
        rows = [r for r in rows if geometry(r) == first]
    actors = {name: build(name, args.cache.resolve(), args.repo.resolve(), args.lake, args.cc, args.rustc)
              for name in sorted({r["actor"] for r in rows})}
    with tempfile.TemporaryDirectory(prefix="vive-btree-pages-") as temporary:
        directory = args.raw.resolve() if args.raw else Path(temporary)
        directory.mkdir(parents=True, exist_ok=True)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            results = list(pool.map(lambda r: observe(r, actors[r["actor"]] / r["program"], directory), rows))
    equal = sum(r["events"]["Ir"] == r["original_events"]["Ir"] for r in results)
    full_events = sum(r["events"] == r["original_events"] for r in results)
    report = dict(profile=args.profile, full=args.full, children=len(results), exact_original_Ir=equal,
                  exact_original_event_vectors=full_events, rows=results)
    if args.json_out:
        args.json_out.write_text(json.dumps(report, indent=2) + "\n")
    print(f"{args.profile}: {len(results)} complete outputs, {equal} original Ir totals, "
          f"{full_events} original event vectors matched")


if __name__ == "__main__":
    main()
