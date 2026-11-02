import argparse
from datetime import datetime, timezone
import difflib
import json
import os
import platform
import re
from pathlib import Path
import shutil
import sys

from .build import command, compile_native, prepare, revision
from .catalog import Case, ROOT, case_rows, load_catalog, selected
from .measure import check, host, render, sample


def read(path):
    return json.loads(path.read_text())


def write(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n")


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
        output = command([objdump, "-d", obj])
        asm[arm] = [line for line in output.splitlines(keepends=True) if str(obj) not in line]
        (dest / f"{arm}.asm").write_text("".join(asm[arm]))
    if "before" in asm:
        for filename, before, after in [
            ("assembly.diff", asm["before"], asm["after"]),
            ("generated-c.diff", (sources / "before.c").read_text().splitlines(keepends=True),
             (sources / "after.c").read_text().splitlines(keepends=True)),
        ]:
            (dest / filename).write_text("".join(difflib.unified_diff(before, after, "before", "after")))
    print(f"Generated sources: {sources}\nNative compile commands: {Path(product['driver']).parent / 'commands.json'}")
    print(f"Disassembly and before/after diffs: {dest}")
    if (directory / "results.json").is_file():
        results = read(directory / "results.json")
        if name in results["results"]:
            results["results"] = {name: results["results"][name]}
            render(results)


def main(argv=None):
    parser = argparse.ArgumentParser(prog="./benchmarks/bench", description="Vive native microbenchmarks")
    sub = parser.add_subparsers(dest="action", required=True)
    sub.add_parser("list", help="show case names and the workload each models")
    for action in ("prepare", "check", "run"):
        p = sub.add_parser(action)
        p.add_argument("cases", nargs="*")
        p.add_argument("--out", type=Path, help="artifact directory (default: timestamped research cache)")
        p.add_argument("--after", type=Path, default=ROOT, help="post-unification compiler checkout")
        p.add_argument("--before", type=Path, help="comparison compiler checkout")
        p.add_argument("--lake", help="Lake executable (default: PATH or the pinned repository toolchain cache)")
        if action != "prepare":
            sources = p.add_mutually_exclusive_group()
            sources.add_argument("--prepared", type=Path, help="compile a portable prepared directory")
            sources.add_argument("--built", type=Path, help="reuse a previous native build on this machine")
            p.add_argument("--cc", default=os.environ.get("CC") or ("/usr/bin/clang" if platform.system() == "Darwin" else "clang"))
            p.add_argument("--cxx", default=os.environ.get("CXX") or ("/usr/bin/clang++" if platform.system() == "Darwin" else "clang++"))
            p.add_argument("--rustc", default="rustc")
            p.add_argument("--jobs", type=int, default=4)
            p.add_argument("--cpu", type=int, help="pin measurement to a Linux logical CPU")
            p.add_argument("--seed", type=int, default=20261102)
        if action == "run":
            p.add_argument("--variant", nargs=2, action="append", default=[], metavar=("LABEL", "LIBRARY"),
                           help="pair a diagnostic library with the same exported ABI in a --built kernel")
            p.add_argument("--blocks", type=int, default=16)
            p.add_argument("--sample-ms", type=float, default=3.0, help="target duration for the fastest arm")
    p = sub.add_parser("report")
    p.add_argument("result", type=Path)
    p = sub.add_parser("diagnose")
    p.add_argument("case")
    p.add_argument("--out", type=Path, required=True, help="run directory containing build.json")
    p.add_argument("--objdump", default=shutil.which("llvm-objdump") or "objdump")
    args = parser.parse_args(argv)
    if args.action == "report":
        render(read(args.result))
        return
    if args.action == "diagnose":
        diagnose(args.out.resolve(), args.case, args.objdump)
        return
    kernels, catalog = load_catalog()
    if args.action == "list":
        for c in catalog.values():
            print(f"{c.name:<20} {c.units_per_call} {c.unit}/call  {kernels[c.kernel].description}")
        return
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    out = (args.out or ROOT / ".research-cache/microbench" / stamp).resolve()
    out.mkdir(parents=True, exist_ok=True)
    built = getattr(args, "built", None)
    prepared = getattr(args, "prepared", None)
    if built:
        build = read(built.resolve() / "build.json")
        meta = build["manifest"]
    elif prepared:
        prepared = prepared.resolve()
        meta = read(prepared / "manifest.json")
    else:
        cases = selected(catalog, args.cases)
        if not cases:
            raise ValueError("no benchmark cases found")
        prepared = out if args.action == "prepare" else out / "prepared"
        meta = prepare(prepared, kernels, cases, args.after, args.before, args.lake)
    if args.action == "prepare":
        print(f"Portable inputs: {prepared}")
        return
    available = build["cases"] if built else meta["cases"]
    cases = selected({c["name"]: Case(**c) for c in available}, args.cases)
    if not built:
        products, flags = compile_native(prepared, out / "native", meta, cases, args.cc, args.cxx, args.rustc, args.jobs)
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
    check(cases, build["products"], args.seed)
    if args.action == "run":
        if args.blocks < 1 or args.sample_ms <= 0:
            parser.error("--blocks and --sample-ms must be positive")
        report = {"suite_revision": meta["suite_revision"], "workload_dirty": meta["workload_dirty"],
                  "runner_revision": revision(ROOT),
                  "compilers": meta["compilers"], "toolchains": build["toolchains"], "host": machine,
                  "seed": args.seed, "blocks": args.blocks, "sample_ms": args.sample_ms, "results": {}}
        for c in cases:
            report["results"][c.name] = sample(c, build["products"][c.kernel], args.blocks, args.sample_ms, args.seed)
            write(out / "results.json", report)
        render(report)
    print(f"Artifacts: {out}")


def cli():
    try:
        main()
    except (OSError, ValueError, RuntimeError) as exc:
        sys.exit(str(exc))


if __name__ == "__main__":
    cli()
