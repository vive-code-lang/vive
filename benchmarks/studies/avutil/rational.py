"""Measure the ten public FFmpeg rational APIs on their original 1,024 media-clock inputs."""
import argparse
import csv
import gzip
import json
import os
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
from pathlib import Path
import random
import re
import shlex
import shutil
import statistics
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import registered
from avutil.rational.build import library, recipe
from rational_receipts import OPERATIONS, check_outputs, historical_summary, public_call

HERE = Path(__file__).resolve().parent
SUBJECT = HERE / "subjects/rational"
EVIDENCE = HERE / "evidence/rational"


def archive():
    with gzip.open(EVIDENCE / "linux.json.gz", "rt") as stream:
        return json.load(stream)


def replay_archive():
    receipt = archive()
    with gzip.open(EVIDENCE / "samples.tsv.gz", "rt") as stream:
        rows = [{k: v if k in ("cohort", "kind", "operation", "arm") else int(v) for k, v in row.items()}
                for row in csv.DictReader(stream, delimiter="\t")]
    grouped = defaultdict(list)
    for row in rows:
        grouped[(row["cohort"], row["kind"], row["operation"], row["pair"])].append(row)
    for group in grouped.values():
        check_outputs(group)
    batches = [receipt["batch_sizes"][op] for op in OPERATIONS]
    summaries = {}
    for cohort, metadata in receipt["cohorts"].items():
        timed = [r for r in rows if r["cohort"] == cohort and r["kind"] == "timed"]
        summaries[cohort] = historical_summary(timed, metadata["arms"], batches)
        if summaries[cohort] != receipt["summaries"][cohort]:
            raise ValueError(f"{cohort} paired timings differ from the historical receipt")
    return {"ffmpeg_revision": receipt["ffmpeg_revision"], "source_revisions": source_revisions(receipt),
            "cohorts": receipt["cohorts"], "operations": list(OPERATIONS), "raw_rows": len(rows),
            "timed_rows": sum(r["kind"] == "timed" for r in rows), "summaries": summaries}


def source_revisions(receipt):
    return {key: receipt[key] for key in ("released_source", "selected_source", "integer_compiler_released",
                                          "ieee_compiler_released", "unified_compiler_selected", "checked_count_donor")}


def sources(directory, variant, legacy):
    avutil = directory / "ports/ffmpeg/avutil"
    rational = avutil / "rational"
    rational.mkdir(parents=True)
    (avutil / "time").mkdir()
    shutil.copyfile(SUBJECT / "time.vive", avutil / "time/time.vive")
    for name in ("reduce.vive", "float.vive", "nearest.vive", "rational.vive"):
        shutil.copyfile(SUBJECT / name, rational / name)
    if variant != "selected":
        registered.run(["patch", "-s", "-p1", "-i", SUBJECT / (variant + ".patch")], cwd=directory)
    if not legacy:
        for file in avutil.rglob("*.vive"):
            file.write_text(file.read_text().replace("import storage\n", ""))
    return rational


def compile_products(args, out):
    receipt = archive()
    cores = {"after": (args.core.resolve(), args.revision)}
    if args.before_core:
        cores["before"] = (args.before_core.resolve(), args.before_revision)
    if args.released_core:
        cores["released-integer"] = (args.released_core.resolve(), args.released_revision)
        cores["released-ieee"] = (args.released_ieee_core.resolve(), args.released_ieee_revision)
    revisions = {arm: rev or registered.run(["git", "-C", core, "rev-parse", "HEAD"]).strip()
                 for arm, (core, rev) in cores.items()}
    for issuer, pin in (("released-integer", "integer_compiler_released"), ("released-ieee", "ieee_compiler_released")):
        if issuer in revisions and not receipt[pin].startswith(revisions[issuer]):
            raise ValueError(f"{issuer} requires its original recorded revision {receipt[pin]}")
    for core, _ in cores.values():
        if not (core / ".lake/build/bin/nativeC").is_file():
            from benchmarks.build import lake_for
            registered.run([lake_for(core, args.lake), "build", "nativeC"], cwd=core)
    upstream = registered.source(args)
    sdk = registered.stock(args, upstream, target_features=True, optflags="-O3")
    static = sdk / "libavutil/libavutil.a"
    include = ["-I", sdk, "-I", upstream]
    config = (sdk / "ffbuild/config.mak").read_text()
    system = shlex.split(re.search(r"^EXTRALIBS-avutil=(.*)$", config, re.M)[1])

    overlay = out / "upstream"
    changed = overlay / "libavutil/rational.c"
    changed.parent.mkdir(parents=True)
    shutil.copyfile(upstream / "libavutil/rational.c", changed)
    registered.run(["patch", "-s", "-p1", "-i", SUBJECT / "registration.patch"], cwd=overlay)
    source_path = Path(re.search(r"^SRC_PATH=(.*)$", config, re.M)[1])
    obj = overlay / "rational.o"
    compile_c = recipe(sdk, str(source_path / "libavutil/rational.c"),
                               "libavutil/rational.o", " -o libavutil/rational.o ")
    for i, flag in enumerate(compile_c):
        if flag.endswith("/rational.c"):
            compile_c[i] = changed
        elif flag.endswith("/rational.d"):
            compile_c[i] = overlay / "rational.d"
    compile_c[compile_c.index("-o") + 1] = obj
    compile_c[1:1] = ["-DCONFIG_LIBVIVE_RATIONAL=1", "-I", SUBJECT, "-iquote", upstream / "libavutil"]
    registered.run(compile_c, cwd=sdk)
    imported = set(registered.run(["nm", "-u", obj]).split())
    missing = [name for name in OPERATIONS if not any(s.lstrip("_") == "vive_" + name for s in imported)]
    if missing:
        raise ValueError(f"checked public registration omitted {missing}")

    products = {"stock": None}
    for issuer in ("after", "before"):
        if issuer in cores:
            for variant in args.variants:
                products[issuer + "-" + variant] = (cores[issuer][0], variant, None)
    if args.released_core:
        products["original-released"] = (cores["released-integer"][0], "released",
                                         cores["released-ieee"][0] / ".lake/build/bin/nativeC")

    def build(item):
        label, variant = item
        target = out / label
        target.mkdir()
        checked = []
        if variant:
            core, spelling, ieee = variant
            runtime = core / "runtime"
            subject = sources(target / "inputs", spelling, not (runtime / "vive_core.h").is_file())
            exports = library(target / "exports", core / ".lake/build/bin/nativeC", args.export_cc or args.cc,
                              runtime=runtime, source=subject, ieee_native=ieee)
            checked = [obj, exports]
        for name, source in (("calls", SUBJECT / "calls.c"), ("images", HERE / "rational_images.c")):
            registered.run([args.cc, "-std=c11", "-O2", *include, source, *checked, static, *system,
                            "-lm", "-pthread", "-o", target / name])
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(build, products.items()))
    features = (sdk / "config.h").read_text()
    metadata = {"ffmpeg_revision": receipt["ffmpeg_revision"], "source_revisions": source_revisions(receipt),
                "core_revisions": revisions, "registered_exports": list(OPERATIONS), "arms": list(products),
                "public_cc": registered.run([compile_c[0], "--version"]).splitlines()[0],
                "driver_cc": registered.run([args.cc, "--version"]).splitlines()[0],
                "export_cc": registered.run([args.export_cc or args.cc, "--version"]).splitlines()[0],
                "stock_config": {field: re.search(r"^" + field + r"=(.*)$", config, re.M)[1]
                                 for field in ("CC", "CFLAGS")},
                "stock_features": {field: int(re.search(r"^#define " + field + r" ([01])$", features, re.M)[1])
                                   for field in ("ARCH_X86_64", "HAVE_FAST_CLZ", "HAVE_FAST_CMOV")}}
    (out / "products.json").write_text(json.dumps(metadata, indent=2) + "\n")
    return metadata


def measure(args, out, metadata):
    arms = metadata["arms"]
    cpu = -1
    if hasattr(os, "sched_getaffinity"):
        cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cpu})
    elif args.cpu is not None:
        raise ValueError("--cpu requires Linux CPU affinity")
    reference = subprocess.check_output([out / "stock/images"])
    if len(reference) != 1024 * 11 * 8:
        raise ValueError("incomplete stock rational result image")
    for arm in arms[1:]:
        observed = subprocess.check_output([out / arm / "images"])
        if observed != reference:
            where = next((i for i, pair in enumerate(zip(observed, reference)) if pair[0] != pair[1]),
                         min(len(observed), len(reference)))
            raise ValueError(f"{arm} differs from stock at input {where // 88}, result word {where % 88 // 8}")
    order_template = arms.copy()
    if args.order_seed is not None:
        random.Random(args.order_seed).shuffle(order_template)
    rows, summaries = [], {}
    blocks = args.blocks or len(arms)
    for name in args.operations:
        op = OPERATIONS.index(name)
        pairs = []
        for block in range(blocks):
            shift = (op + block) % len(arms)
            order = order_template[shift:] + order_template[:shift]
            group = []
            for position, arm in enumerate(order):
                row = public_call(out / arm / "calls", op, args.calls, cpu)
                group.append(dict(operation=name, arm=arm, block=block, position=position, **row))
            check_outputs(group)
            rows.extend(group)
            pairs.append({r["arm"]: r for r in group})
        summaries[name] = {arm: {"wall_ns_per_call": statistics.median(p[arm]["wall_ns"] / args.calls for p in pairs),
                                "thread_ns_per_call": statistics.median(p[arm]["thread_ns"] / args.calls for p in pairs),
                                "paired_wall_over_stock": statistics.median(p[arm]["wall_ns"] / p["stock"]["wall_ns"] for p in pairs)}
                           for arm in arms}
    return {**metadata, "host": registered.host(None if cpu < 0 else cpu), "blocks": blocks, "calls": args.calls, "order_seed": args.order_seed,
            "data_seed": 4625223, "input_rows": 1024, "matched_public_results_per_arm": 10240,
            "av_reduce_exact_flags_per_arm": 1024, "summaries": summaries, "samples": rows}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--archive", action="store_true", help="regrade the five original Linux cohorts and all 2,180 rows")
    cli.add_argument("--variants", nargs="+", choices=("released", "stein", "portable", "selected", "gcd-swap-control"),
                     default=["released", "stein", "portable", "selected"])
    cli.add_argument("--source", type=Path, help="local FFmpeg 8.1.1 source")
    cli.add_argument("--stock-build", type=Path, help="matching static FFmpeg SDK")
    cli.add_argument("--core", type=Path, default=registered.ROOT / "core")
    cli.add_argument("--before-core", type=Path)
    cli.add_argument("--revision")
    cli.add_argument("--before-revision")
    cli.add_argument("--released-core", type=Path, help="original released integer issuer, paired with --released-ieee-core")
    cli.add_argument("--released-ieee-core", type=Path, help="original released floating-point issuer")
    cli.add_argument("--released-revision")
    cli.add_argument("--released-ieee-revision")
    cli.add_argument("--cc", default="clang")
    cli.add_argument("--export-cc", help="C compiler for Vive exports, GCC 13 in the original study")
    cli.add_argument("--jobs", type=int, default=4)
    cli.add_argument("--lake")
    cli.add_argument("--cache", type=Path, default=registered.ROOT / ".research-cache/microbench/avutil")
    cli.add_argument("--cpu", type=int)
    cli.add_argument("--operations", nargs="+", choices=OPERATIONS, default=OPERATIONS,
                     help="time selected public functions after checking the complete public result image")
    cli.add_argument("--calls", type=int, default=4096, help="timed calls per operation, in complete 1,024-input passes")
    cli.add_argument("--blocks", type=int, help="balanced paired blocks, one complete arm rotation by default")
    cli.add_argument("--order-seed", type=int, help="shuffle the initial arm order before balanced rotations")
    group = cli.add_mutually_exclusive_group()
    group.add_argument("--out", type=Path, help="new directory for the public clients and generated checked C")
    group.add_argument("--built", type=Path, help="rerun clients from a previous --out")
    args = cli.parse_args()
    if args.archive:
        print(json.dumps(replay_archive(), indent=2))
        return
    if args.calls <= 0 or args.calls % 1024 or args.blocks is not None and args.blocks < 1:
        cli.error("--calls must be a positive multiple of 1,024 and --blocks must be positive")
    if bool(args.released_core) != bool(args.released_ieee_core):
        cli.error("both original released issuer directories are required")
    args.cache = args.cache.resolve()
    if args.out:
        args.out.mkdir(parents=True)
    destination = nullcontext(args.out or args.built) if args.out or args.built else tempfile.TemporaryDirectory(prefix="vive-rational-")
    with destination as path:
        out = Path(path).resolve()
        metadata = json.loads((out / "products.json").read_text()) if args.built else compile_products(args, out)
        print(json.dumps(measure(args, out, metadata), indent=2))


if __name__ == "__main__":
    main()
