"""Replay the original complete binary-search calls with selected bounds guards removed."""
import argparse
import csv
import importlib.util
import json
import os
from pathlib import Path
from statistics import median, quantiles
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.core.binary_search_bounds.build import ALGORITHMS, EDITIONS, ISSUERS, compiler, inputs, products
from benchmarks.toolchain_sources import prepare_core


CASES = ((4096, 0), (4096, 1), (65536, 0), (65536, 1))
WITNESSES = ((0, 0), (1, 0), (2, 1), (17, 1), *CASES)
MASK = (1 << 64) - 1


def journal(edition):
    labels = dict(zip(EDITIONS[edition.journal].methods, edition.methods, strict=True))
    with (HERE / "history" / (edition.journal+".tsv")).open() as stream:
        return [{k: labels[v] if k == "method" else int(v) for k, v in row.items()}
                for row in csv.DictReader(stream, delimiter="\t")]


def original_oracle(source):
    path = source / ALGORITHMS / "measure.py"
    spec = importlib.util.spec_from_file_location("vive_search_oracle", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.digest


def observe(directory, method, n, mode, repeats, expected):
    output = subprocess.check_output([directory / method, str(n), str(mode), str(repeats)], text=True)
    digest, elapsed = map(int, output.split())
    if digest != (expected * repeats & MASK):
        raise ValueError(f"{method} returned {digest} for {n} words, mode {mode}, {repeats} calls")
    return digest, elapsed


def summarize(rows, reference):
    cells = {}
    for row in rows:
        key = (row["n"], row["mode"])
        by_method = cells.setdefault(key, {})
        by_method.setdefault(row["method"], {})[row["trial"]] = row["elapsed_ns"] / row["repeats"]
    result = []
    for (n, mode), methods in sorted(cells.items()):
        base = methods[reference]
        ratios = {}
        for method, trials in methods.items():
            paired = [value / base[trial] for trial, value in trials.items()]
            ratios[method] = {"median": median(paired), "pairs": len(paired)}
            if len(paired) > 1:
                ratios[method]["quartiles"] = quantiles(paired, method="inclusive")
        result.append({"n": n, "order": "mixed" if mode else "ordered",
                       "median_ns_per_complete_call": {k: median(v.values()) for k, v in methods.items()},
                       "reference": reference, "paired_to_reference": ratios})
    return result


def run_edition(args, edition):
    cases = set(CASES if args.full or args.history else CASES[:2])
    if args.shape:
        cases = {(int(shape.split("-")[0]), int(shape.endswith("-mixed"))) for shape in args.shape}
    original = [row for row in journal(edition) if (row["n"], row["mode"]) in cases]
    if args.history:
        return {"edition": edition.name, "source_revision": edition.revision,
                "observation": "retained native clock", "summary": summarize(original, edition.methods[0]), "rows": original}
    started = time.monotonic()
    source = inputs(args.repo, args.cache, edition)
    if args.stage_only:
        cores = {name: str(prepare_core(args.repo, args.cache, ISSUERS[name])) for name in edition.issuers}
        return {"edition": edition.name, "source_revision": edition.revision,
                "source": str(source), "issuer_sources": cores, "staging_seconds": time.monotonic()-started}
    cores = {name: compiler(args.repo, args.cache, name, getattr(args, name+"_core"), args.lake)
             for name in edition.issuers}
    directory = products(args, edition, source, cores)
    setup_seconds = time.monotonic()-started
    digest = original_oracle(source)
    witnesses = []
    for n, mode in WITNESSES:
        expected = digest("search", n, mode)
        for method in edition.methods:
            actual, _ = observe(directory, method, n, mode, 1, expected)
            witnesses.append({"n": n, "mode": mode, "method": method, "digest": actual})
    samples = []
    if not args.check_only:
        for row in original:
            if not args.full and row["trial"] >= 2:
                continue
            n, mode, method = row["n"], row["mode"], row["method"]
            repeats = row["repeats"] if args.full else 1
            actual, ns = observe(directory, method, n, mode, repeats, digest("search", n, mode))
            samples.append({**row, "repeats": repeats, "elapsed_ns": ns, "digest": actual})
    return {"edition": edition.name, "source_revision": edition.revision,
            "observation": "complete native search calls", "setup_seconds": setup_seconds,
            "issuer_revisions": {name: ISSUERS[name] for name in edition.issuers},
            "run_seconds": time.monotonic()-started-setup_seconds,
            "compilers": json.loads((directory / "build.json").read_text())["versions"],
            "witnesses": witnesses, "summary": summarize(samples, edition.methods[0]), "rows": samples}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--edition", choices=(*EDITIONS, "both"), default="both")
    p.add_argument("--shape", action="append", choices=[f"{n}-"+("mixed" if mode else "ordered") for n, mode in CASES])
    action = p.add_mutually_exclusive_group()
    action.add_argument("--full", action="store_true", help="replay 24 historical trials at eight calls per child")
    action.add_argument("--history", action="store_true", help="regrade the retained 384/576 clock rows")
    action.add_argument("--stage-only", action="store_true", help="restore the original library, driver, controls and compiler source")
    action.add_argument("--check-only", action="store_true", help="check all original input digests without timing the paired schedule")
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_BINARY_SEARCH_BOUNDS_CACHE",
                                                                     ROOT / ".research-cache/binary-search-bounds")))
    for name in ISSUERS:
        p.add_argument("--"+name+"-core", type=Path, help="prepared original Core issuer")
    p.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    for name, default in (("cc", "clang"), ("cxx", "clang++"), ("rustc", "rustc")):
        p.add_argument("--"+name, default=os.environ.get(name.upper(), default))
    p.add_argument("--cpu", type=int)
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    if args.edition == "frozen" and args.history:
        p.error("the frozen issuers have a fresh comparison; use --full to replay its four-role order")
    editions = [EDITIONS["midpoint"], EDITIONS["window"]] if args.edition == "both" else [EDITIONS[args.edition]]
    result = {"cpu": args.cpu, "editions": [run_edition(args, edition) for edition in editions]}
    output = json.dumps(result, indent=2)+"\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(output)
        for edition in result["editions"]:
            print(edition["edition"], len(edition.get("witnesses", ())), "digest witnesses,",
                  len(edition.get("rows", ())), "clock rows")
    else:
        sys.stdout.write(output)


if __name__ == "__main__":
    main()
