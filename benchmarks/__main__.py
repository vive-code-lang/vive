import argparse
from datetime import datetime, timezone
import difflib
import gzip
import json
import os
import platform
import re
from pathlib import Path
import shutil
import sys

from .build import command, prepare, revision
from .catalog import Case, ROOT, case_rows, load_catalog, selected
from .comparison import compare, render_comparison
from .coverage import describe, lookup, records
from .inputs import PINS, install
from .native_build import compile_native
from .suite import native_cases, study
from .measure import check, host, invoke, render, sample


def read(path):
    if path.suffix == ".gz":
        with gzip.open(path, "rt") as stream:
            return json.load(stream)
    return json.loads(path.read_text())


def write(path, data):
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(data, indent=2) + "\n")
    temporary.replace(path)


def diagnose(directory, name, objdump):
    build = read(directory / "build.json")
    case = next((c for c in build["cases"] if c["name"] == name), None)
    if case is None:
        raise ValueError(f"{name} was not built in {directory}")
    key = case["kernel"]
    product = build["products"][key]
    dest = directory / "diagnostics" / name
    dest.mkdir(parents=True, exist_ok=True)
    sources = Path(build["prepared"]) / "kernels" / key
    asm = {}
    for arm, binding in product["arms"].items():
        obj = Path(binding["object"])
        output = command([objdump, "-dr", obj])
        asm[arm] = [line for line in output.splitlines(keepends=True) if str(obj) not in line]
        (dest / f"{arm}.asm").write_text("".join(asm[arm]))
    artifacts = "Disassembly"
    if "before" in asm:
        artifacts = "Disassembly and before/after diffs"
        for filename, before, after in [
            ("assembly.diff", asm["before"], asm["after"]),
            ("generated-c.diff", (sources / "before.c").read_text().splitlines(keepends=True),
             (sources / "after.c").read_text().splitlines(keepends=True)),
        ]:
            (dest / filename).write_text("".join(difflib.unified_diff(before, after, "before", "after")))
    print(f"Generated sources: {sources}\nNative compile commands: {Path(product['driver']).parent / 'commands.json'}")
    print(f"{artifacts}: {dest}")
    if (directory / "results.json").is_file():
        results = read(directory / "results.json")
        if name in results["results"]:
            results["results"] = {name: results["results"][name]}
            render(results)


def main(argv=None):
    parser = argparse.ArgumentParser(prog="./benchmarks/bench", description="Vive native microbenchmarks")
    sub = parser.add_subparsers(dest="action", required=True)
    inputs = sub.add_parser("inputs", help="fetch pinned application sources for selected benchmarks")
    inputs.add_argument("projects", nargs="+", choices=sorted(PINS))
    listing = sub.add_parser("list", help="show maintained native cases or matching named cases")
    listing.add_argument("cases", nargs="*", help="case names or quoted shell patterns")
    listing.add_argument("--area", action="append", default=[])
    listing.add_argument("--representative", action="store_true", help="select the first shape of each kernel")
    history = sub.add_parser("coverage", help="look up historical evidence, native cases and study records")
    history.add_argument("query", nargs="?", help="find a case, study, source or title")
    history.add_argument("--area", action="append", default=[])
    history.add_argument("--details", action="store_true", help="show individual studies and timing boundaries")
    history.add_argument("--json", action="store_true")
    history.add_argument("--without-executable", action="store_true", help="include only records without a linked native case or bounded study")
    experiments = sub.add_parser("study", help="list or run a maintained standalone study")
    experiments.add_argument("--area", action="append", default=[])
    experiments.add_argument("name", nargs="?")
    experiments.add_argument("extra", nargs=argparse.REMAINDER, help="arguments forwarded to the selected study")
    for action in ("prepare", "check", "run"):
        p = sub.add_parser(action)
        p.add_argument("cases", nargs="*")
        p.add_argument("--area", action="append", default=[], help="maintained suite area (repeat to combine areas)")
        p.add_argument("--representative", action="store_true", help="select the first shape of each kernel")
        p.add_argument("--out", type=Path, help="artifact directory (default: timestamped research cache)")
        p.add_argument("--after-without", action="append", default=[], metavar="PASS",
                       help="disable an optional optimizer pass in the after arm (repeatable)")
        p.add_argument("--after", type=Path, default=ROOT, help="candidate checkout or Python with vive-compiler installed")
        p.add_argument("--before", type=Path, help="baseline checkout or Python with vive-compiler installed")
        p.add_argument("--compiler-stdlib", action="store_true",
                       help="select each compiler's standard library for explicit core/std sources and imports")
        p.add_argument("--lake", help="Lake executable (default: PATH or the pinned repository toolchain cache)")
        p.add_argument("--jobs", type=int, default=4, help="parallel exports and native builds")
        if action != "prepare":
            sources = p.add_mutually_exclusive_group()
            sources.add_argument("--prepared", type=Path, help="compile a portable prepared directory")
            sources.add_argument("--built", type=Path, help="reuse a previous native build on this machine")
            p.add_argument("--cc", default=os.environ.get("CC") or ("/usr/bin/clang" if platform.system() == "Darwin" else "clang"))
            p.add_argument("--cxx", default=os.environ.get("CXX"), help="C++ driver (defaults to the clang++ sibling of --cc)")
            p.add_argument("--rustc", default="rustc")
            p.add_argument("--cpu", type=int, help="pin measurement to a Linux logical CPU")
            p.add_argument("--seed", type=int, default=20261102)
        if action == "run":
            p.add_argument("--variant", nargs=2, action="append", default=[], metavar=("LABEL", "LIBRARY"),
                           help="pair a diagnostic library with the same exported ABI in a --built kernel")
            p.add_argument("--quick", action="store_true", help="use the default eight-block, 1 ms screen")
            p.add_argument("--isolated", action="store_true", help="start a fresh driver for every observation")
            p.add_argument("--blocks", type=int, default=8, help="paired blocks per case (default: 8)")
            p.add_argument("--sample-ms", type=float, default=1.0, help="target milliseconds for the fastest arm (default: 1)")
    p = sub.add_parser("report")
    p.add_argument("result", type=Path)
    p.add_argument("cases", nargs="*", help="case names or quoted patterns")
    p.add_argument("--rank", choices=["before", "cpp", "rust"], help="largest after/baseline paired ratio first")
    p.add_argument("--limit", type=int)
    p = sub.add_parser("compare", help="inspect repeated paired ratios across machines or seeds")
    p.add_argument("results", nargs="+", type=Path)
    p.add_argument("--baseline", choices=["before", "cpp", "rust"], default="before")
    p.add_argument("--case", action="append", default=[], help="case name or quoted pattern")
    p.add_argument("--status", choices=["slower", "faster", "mixed", "unresolved"])
    p.add_argument("--minimum-effect", type=float, default=0.0, help="fractional change, e.g. 0.05")
    p.add_argument("--limit", type=int)
    p = sub.add_parser("replay", help="reproduce one native observation using its original inputs")
    p.add_argument("case")
    p.add_argument("--built", required=True, type=Path)
    p.add_argument("--arm", default="after")
    p.add_argument("--calls", type=int, default=0)
    p.add_argument("--seed", type=int, default=20261102)
    p = sub.add_parser("diagnose")
    p.add_argument("case")
    p.add_argument("--out", type=Path, required=True, help="run directory containing build.json")
    p.add_argument("--objdump", default=shutil.which("llvm-objdump") or "objdump")
    args = parser.parse_args(argv)
    if args.action == "inputs":
        for project in args.projects:
            print(f"{project}@{PINS[project]}: {install(project)}")
        return
    if args.action == "compare":
        reports = [read(path) for path in args.results]
        rows = compare(reports, args.baseline, args.minimum_effect, args.case)
        render_comparison(reports, rows, args.status, args.limit)
        return
    if args.action == "replay":
        build = read(args.built / "build.json")
        available = {row["name"]: Case(**row) for row in build["cases"]}
        case, = selected(available, [args.case])
        product = build["products"][case.kernel]
        if args.arm not in product["arms"]:
            raise ValueError(f"{args.arm} was not built for {case.name}")
        ns, checksum = invoke(product, args.arm, case, args.calls, args.seed)
        print(f"{case.name}\t{args.arm}\t{args.calls} calls\tseed {args.seed}\t{ns} ns\tchecksum {checksum}")
        return
    if args.action == "study":
        study(args.name, args.area, args.extra)
        return
    if args.action == "coverage":
        rows = lookup(records(args.area), args.query, args.without_executable)
        if args.json:
            print(json.dumps(rows, indent=2))
        else:
            describe(rows, args.details or bool(args.query))
        return
    if args.action == "report":
        report = read(args.result)
        rows = report["results"]
        if args.cases:
            from fnmatch import fnmatchcase
            rows = {name: row for name, row in rows.items() if any(fnmatchcase(name, p) for p in args.cases)}
        if args.rank:
            if not all(args.rank in row["after_over"] for row in rows.values()):
                raise ValueError(f"the report contains no common {args.rank} baseline")
            rows = dict(sorted(rows.items(), key=lambda item: item[1]["after_over"][args.rank]["median"], reverse=True))
        if args.limit is not None:
            rows = dict(list(rows.items())[:args.limit])
        if not rows:
            raise ValueError("no matching results")
        render({**report, "results": rows})
        return
    if args.action == "diagnose":
        diagnose(args.out.resolve(), args.case, args.objdump)
        return
    built = getattr(args, "built", None)
    prepared = getattr(args, "prepared", None)
    if (built or prepared) and args.compiler_stdlib:
        parser.error("--compiler-stdlib selects sources when preparing a fresh build")
    if built:
        build = read(built.resolve() / "build.json")
        meta = build["manifest"]
        catalog = {row["name"]: Case(**row) for row in build["cases"]}
    elif prepared:
        prepared = prepared.resolve()
        meta = read(prepared / "manifest.json")
        catalog = {row["name"]: Case(**row) for row in meta["cases"]}
    else:
        kernels, catalog = load_catalog()
    cases = native_cases(catalog, args.cases, args.area, args.representative, saved=bool(built or prepared))
    if args.action == "list":
        for c in cases:
            print(f"{c.name:<20} {c.units_per_call} {c.unit}/call  {kernels[c.kernel].description}")
        return

    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    out = (args.out or ROOT / ".research-cache/microbench" / stamp).resolve()
    out.mkdir(parents=True, exist_ok=True)
    if not built and not prepared:
        prepared = out if args.action == "prepare" else out / "prepared"
        meta = prepare(prepared, kernels, cases, args.after, args.before, args.lake, args.jobs, args.after_without,
                       compiler_stdlib=args.compiler_stdlib)
    if args.action == "prepare":
        print(f"Portable inputs: {prepared}")
        return
    if not built:
        cc = Path(args.cc)
        cxx = args.cxx or (str(cc.with_name(cc.name.replace("clang", "clang++", 1)))
                           if re.fullmatch(r"(?:.*-)?clang(?:-[0-9.]+)?", cc.name) else "clang++")
        products, flags = compile_native(prepared, out / "native", meta, cases, args.cc, cxx, args.rustc, args.jobs)
        build = {"manifest": meta, "cases": case_rows(cases), "prepared": str(prepared),
                 "products": products, "toolchains": flags}
    if getattr(args, "variant", None):
        if not built or len({c.kernel for c in cases}) != 1:
            parser.error("--variant requires --built and cases from a single kernel")
        arms = build["products"][cases[0].kernel]["arms"]
        for label, path in args.variant:
            if label in arms or not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_-]*", label):
                parser.error(f"invalid or duplicate variant label: {label}")
            library = str(Path(path).resolve(strict=True))
            arms[label] = {"library": library, "object": library, "symbol": arms["after"]["symbol"]}
    build["cases"] = case_rows(cases)
    write(out / "build.json", build)
    machine = host(args.cpu)
    if args.action == "check":
        passed, failures = check(cases, build["products"], args.seed, args.jobs if args.cpu is None else 1)
        write(out / "verification.json", {"suite_revision": meta["suite_revision"], "host": machine,
              "compilers": meta["compilers"], "applications": meta.get("applications", {}),
              "seed": args.seed, "checksums": passed, "failures": failures})
        if failures:
            raise RuntimeError(f"{len(failures)} cases failed. See {out / 'verification.json'}")
    if args.action == "run":
        if args.blocks < 1 or args.sample_ms <= 0:
            parser.error("--blocks and --sample-ms must be positive")
        report = {"suite_revision": meta["suite_revision"], "workload_dirty": meta["workload_dirty"],
                  "runner_revision": revision(ROOT), "applications": meta.get("applications", {}),
                  "compilers": meta["compilers"], "toolchains": build["toolchains"], "host": machine,
                  "seed": args.seed, "blocks": args.blocks, "sample_ms": args.sample_ms, "results": {}}
        samples = out / "samples"
        samples.mkdir(exist_ok=True)
        failures = {}
        for c in cases:
            try:
                observation = sample(c, build["products"][c.kernel], args.blocks, args.sample_ms, args.seed, args.isolated)
            except (OSError, RuntimeError, ValueError, ZeroDivisionError) as error:
                failures[c.name] = str(error)
                print(f"{c.name}: {error}", file=sys.stderr, flush=True)
                continue
            report["results"][c.name] = observation
            write(samples / (c.name + ".json"), observation)
            print(f"{c.name}: {args.blocks} paired blocks", flush=True)
        report["failures"] = failures
        write(out / "results.json", report)
        if failures:
            raise RuntimeError(f"{len(failures)} cases failed. See {out / 'results.json'}")
        render(report)
    print(f"Artifacts: {out}")


def cli():
    try:
        main()
    except (OSError, ValueError, RuntimeError) as exc:
        sys.exit(str(exc))


if __name__ == "__main__":
    cli()
