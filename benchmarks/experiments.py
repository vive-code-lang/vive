"""Replay the saved source changes with a stock build's driver, flags and runtime."""
import argparse
import json
from pathlib import Path
import subprocess
import sys


from .catalog import MODULE

BENCH = MODULE / "bench"


def compile_variant(study, build, kernel, label, source_name, out):
    product = build["products"][kernel]
    stock = product["arms"]["after"]
    base_arm = {"before.c": "before", "after.c": "after", "baseline.cpp": "cpp"}[source_name]
    link_arm = product["arms"]["before"] if base_arm == "before" else stock
    original_object = product["arms"][base_arm]["object"]
    commands = json.loads((Path(product["driver"]).parent / "commands.json").read_text())
    compile_args = next(cmd.copy() for cmd in commands if cmd[-1] == original_object)
    link_args = next(cmd.copy() for cmd in commands if cmd[-1] == link_arm["library"])

    out.mkdir(parents=True, exist_ok=True)
    source = out / (label + Path(source_name).suffix)
    obj = out / (label + ".o")
    library = out / (label + Path(stock["library"]).suffix)
    original = Path(build["prepared"]) / "kernels" / kernel / source_name
    patch = study / "variants" / kernel / (label + ".patch")
    subprocess.run(["patch", "-s", "-F", "0", "-o", str(source), str(original), str(patch)], check=True)

    compile_args[compile_args.index("-c") + 1] = str(source)
    compile_args[-1] = str(obj)
    link_args[link_args.index(link_arm["object"])] = str(obj)
    link_args[-1] = str(library)
    subprocess.run(compile_args, check=True)
    subprocess.run(link_args, check=True)
    return str(library)


def replay(study, argv=None):
    groups = json.loads((study / "groups.json").read_text())
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("groups", nargs="*", help="experiment names in groups.json (default: all)")
    parser.add_argument("--built", type=Path, required=True, help="stock comparison build directory")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cpu", type=int, help="Linux CPU affinity")
    parser.add_argument("--check-only", action="store_true", help="compile variants and run the corpus without timing")
    parser.add_argument("--seed", type=int, action="append", help="independent cohort seed (repeatable)")
    parser.add_argument("--sample-ms", type=float, default=4.0)
    parser.add_argument("--cycles", type=int, default=4, help="complete arm-order cycles per cohort")
    args = parser.parse_args(argv)
    by_name = {group["name"]: group for group in groups}
    if unknown := set(args.groups) - by_name.keys():
        parser.error("unknown experiments: " + ", ".join(sorted(unknown)))
    built, out = args.built.resolve(), args.out.resolve()
    build = json.loads((built / "build.json").read_text())
    for name in dict.fromkeys(args.groups or by_name):
        group = by_name[name]
        kernel = group["key"]
        product = build["products"][kernel]
        variants = {"same-code": product["arms"]["after"]["library"]}
        for label, source in group["variants"].items():
            variants[label] = compile_variant(study, build, kernel, label, source, out / "native" / kernel)
        if args.check_only:
            for case in build["cases"]:
                if case["name"] in group["cases"]:
                    for lib in variants.values():
                        subprocess.run([product["driver"], case["shape"], lib,
                                        product["arms"]["after"]["symbol"], "0", "143063"], cwd=product.get("inputs"), check=True)
            print(f"{name}: checked all variants", flush=True)
            continue
        for index, seed in enumerate(args.seed or [143063, 990517]):
            rep = chr(ord("a") + index)
            cmd = [sys.executable, str(BENCH), "run", *group["cases"], "--built", str(built),
                   "--out", str(out / f"{name}-{rep}"), "--seed", str(seed), "--sample-ms", str(args.sample_ms),
                   "--blocks", str(args.cycles * (len(product["arms"]) + len(variants)))]
            for label, lib in variants.items():
                cmd.extend(["--variant", label, lib])
            if args.cpu is not None:
                cmd.extend(["--cpu", str(args.cpu)])
            subprocess.run(cmd, check=True)

