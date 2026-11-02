#!/usr/bin/env python3
"""Replay the original audio corpora through all arms at identical buffer addresses."""
import argparse
import json
from pathlib import Path
from statistics import median
import sys

STUDY = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(STUDY.parents[2]))
from benchmarks.build import command
from benchmarks.experiments import compile_variant
from benchmarks.measure import host

CASES = {
    "pcm-endian-s64be": ("audio_pcm_endian", "s64be", "word-row"),
    "pcm24-encode-160": ("audio_convert", "5-160", "counted"),
    "mp3-fixed-s16-f32": ("audio_mp3_fixed", "stereo", "exact-pre-pragma"),
}


def replay(build, name, directory, calls, blocks):
    kernel, shape, label = CASES[name]
    product = build["products"][kernel]
    arms = product["arms"]
    directory.mkdir(parents=True, exist_ok=True)
    variant = compile_variant(STUDY, build, kernel, label, "after.c", directory)
    stock_driver = Path(product["driver"])
    commands = json.loads((stock_driver.parent / "commands.json").read_text())
    compile_args = next(args.copy() for args in commands if args[-1] == str(stock_driver))
    source = Path(build["prepared"]) / "driver" / "driver.cpp"
    compile_args[compile_args.index(str(source))] = str(Path(__file__).with_suffix(".cpp"))
    driver = directory / "placement"
    compile_args[-1] = str(driver)
    command(compile_args)
    args = [driver, shape, calls, blocks]
    for arm in ["after", "cpp", "rust"]:
        args.extend([arm, arms[arm]["library"], arms[arm]["symbol"]])
    args.extend([label, variant, arms["after"]["symbol"]])
    samples = command(args, cwd=product["inputs"])
    (directory / "samples.tsv").write_text(samples)
    if calls == 0:
        return {"checked_placements": 30}
    observations = {}
    for line in samples.splitlines():
        src, dst, _, arm, elapsed, count, _ = line.split("\t")
        observations.setdefault((int(src), int(dst)), {}).setdefault(arm, []).append(int(elapsed) / int(count))
    rows = []
    for (src, dst), values in observations.items():
        ratios = {a: median(c / base for c, base in zip(values[label], values[a])) for a in ["after", "cpp", "rust"]}
        rows.append({"input_mod64": src, "output_mod64": dst, "ns_per_call": {a: median(v) for a, v in values.items()},
                     "control_over": ratios})
    return {"placements": rows, "median_control_over": {a: median(r["control_over"][a] for r in rows)
                                                        for a in ["after", "cpp", "rust"]}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--built", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    build = json.loads((args.built.resolve() / "build.json").read_text())
    machine = host(args.cpu)
    calls, blocks = (0, 1) if args.check_only else (8192, 8)
    out = args.out.resolve()
    cases = {name: replay(build, name, out / name, calls, blocks) for name in CASES}
    (out / "placement.json").write_text(json.dumps({"host": machine, "calls": calls, "blocks": blocks,
                                                   "cases": cases}, indent=2) + "\n")
    for name, result in cases.items():
        print(name, result.get("median_control_over", result))


if __name__ == "__main__":
    main()
