#!/usr/bin/env python3
"""Replay the Xeon empty-pattern match using the original resident frame and measured compiler flags."""
import argparse
import csv
import gzip
import json
import os
import re
import shutil
import statistics
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
KERNEL = "std_primitive_utf8_search"
CASE = "stdlib-utf8-matches-empty-unicode"
SEEDS = (20261102, 7112026)
WORKER = re.compile(r"^([\w.$]+):")
GUARDS = ("L17: if (!(s11 < a0.len))", "L33: if (!(s11 < a0.len))", "L5: if (!(s5 < (*a0).len))")


def invoke(args):
    return subprocess.run(args, check=True, text=True, capture_output=True).stdout


def symbols(path):
    result = {}
    for line in invoke(["nm", "-nS", "--defined-only", path]).splitlines():
        fields = line.split()
        if len(fields) == 4 and fields[2] in ("t", "T"):
            result[fields[3]] = (int(fields[0], 16), int(fields[1], 16))
    return result


def replace_output(command, output):
    result = list(command)
    result[result.index("-o") + 1] = str(output)
    return result


class Products:
    def __init__(self, built, work):
        build = json.loads((built / "build.json").read_text())
        product = build["products"][KERNEL]
        self.work = work
        self.source = Path(build["prepared"]) / "kernels" / KERNEL
        self.native = Path(product["driver"]).parent
        self.stock = {arm: Path(product["arms"][arm]["library"]) for arm in ("before", "after")}
        commands = json.loads((self.native / "commands.json").read_text())
        self.compiles = {arm: next(cmd for cmd in commands if str(self.source / f"{arm}.c") in cmd)
                         for arm in self.stock}
        self.links = {arm: next(cmd for cmd in commands if "-shared" in cmd and str(path) in cmd)
                      for arm, path in self.stock.items()}
        self.workers = {arm: symbols(self.native / f"{arm}.o") for arm in self.stock}
        self.probe = work / "measure"
        prepared = Path(build["prepared"])
        driver = prepared / "driver"
        cxx = next(cmd[0] for cmd in commands if str(driver / "driver.cpp") in cmd)
        invoke([cxx, "-O3", "-std=c++17", "-march=x86-64-v3", "-I", driver, "-I", self.source,
                HERE / "utf8_match_layout.cpp", self.source / "workload.cpp", "-ldl", "-o", self.probe])

    def link(self, arm, obj):
        destination = obj.with_suffix(".so")
        cmd = replace_output(self.links[arm], destination)
        cmd[cmd.index(str(self.native / f"{arm}.o"))] = str(obj)
        invoke(cmd)
        return destination

    def assembly(self, arm, name, edits, extent=None):
        asm = self.work / f"{name}.s"
        cmd = replace_output(self.compiles[arm], asm)
        cmd[cmd.index("-c")] = "-S"
        invoke(cmd)
        lines = []
        for line in asm.read_text().splitlines(keepends=True):
            match = WORKER.match(line)
            if match:
                lines.extend(edits.get(match[1], ()))
            lines.append(line)
        if extent is not None:
            lines.append(f"\n.text\n.org {extent},0x90\n")
        asm.write_text("".join(lines))
        obj = asm.with_suffix(".o")
        cmd = replace_output(self.compiles[arm], obj)
        cmd[cmd.index(str(self.source / f"{arm}.c"))] = str(asm)
        invoke(cmd)
        return self.link(arm, obj)

    def source_variant(self, arm, name, text):
        src = self.work / f"{name}.c"
        src.write_text(text)
        obj = src.with_suffix(".o")
        cmd = replace_output(self.compiles[arm], obj)
        cmd[cmd.index(str(self.source / f"{arm}.c"))] = str(src)
        invoke(cmd)
        return self.link(arm, obj)

    def controls(self, full):
        before, after = self.stock["before"], self.stock["after"]
        before_workers, after_workers = self.workers["before"], self.workers["after"]
        first = next(name for name in before_workers if before_workers[name][0] != after_workers[name][0])
        difference = before_workers[first][0] - after_workers[first][0]
        if first != "vv_p_13" or difference != 16:
            raise ValueError(f"the supplied products have a different first displacement: {first}, {difference}")
        pad = self.assembly("after", "after-pad", {first: [f".fill {difference},1,0x90\n"]})
        before_copy = Path(shutil.copyfile(before, self.work / "before-copy.so"))
        cases = {"stock": (before, after), "identical-before": (before, before_copy), "after-pad": (before, pad)}
        if not full:
            return cases
        pre_pad = self.assembly("before", "before-pad", {first: [f".fill {64-difference},1,0x90\n"]})
        after_copy = Path(shutil.copyfile(after, self.work / "after-copy.so"))
        cases.update({"identical-after": (after, after_copy), "before-pad": (pre_pad, after)})
        for alignment in (64, 256):
            edits = {}
            position = 0
            for name, (_, size) in before_workers.items():
                position = (position + alignment-1) // alignment * alignment
                edits[name] = [f".org {position},0x90\n"]
                extent = max(size, after_workers[name][1])
                position += extent + 128
            left = self.assembly("before", f"before-slots-{alignment}", edits, position + 256)
            right = self.assembly("after", f"after-slots-{alignment}", edits, position + 256)
            ls, rs = symbols(left), symbols(right)
            if any(ls[name][0] != rs[name][0] for name in before_workers):
                raise ValueError("controlled worker addresses differ")
            cases[f"common-{alignment}"] = (left, right)
        old = (self.source / "before.c").read_text()
        new = (self.source / "after.c").read_text()
        guards = [line for line in old.splitlines() if line.startswith(GUARDS)]
        if len(guards) != 3:
            raise ValueError("the three measured bounds checks are absent")
        restored, removed = new, old
        for guarded in guards:
            label, body = guarded.split(": ", 1)
            plain = label + ": " + body.split("; ", 1)[1]
            if restored.count(plain) != 1:
                raise ValueError(f"measured load moved from {label}")
            restored = restored.replace(plain, guarded, 1)
            removed = removed.replace(guarded, plain, 1)
        cases["restore-guards"] = (before, self.source_variant("after", "restored", restored))
        cases["remove-guards"] = (self.source_variant("before", "removed", removed), after)
        return cases


def measurement(products, left, right, seed, calls, blocks, offset, mapping, first):
    output = invoke([products.probe, str(seed), products.stock["before"], left, right, mapping,
                     str(first), str(calls), str(blocks), str(offset)])
    columns = ("block", "order", "arm", "ns", "calls", "input", "pattern", "output", "base", "entry", "digest")
    rows = list(csv.DictReader(output.splitlines(), fieldnames=columns))
    durations = {}
    for row in rows:
        for field in columns[:5]:
            row[field] = int(row[field])
        durations.setdefault(row["block"], {})[row["arm"]] = row["ns"]
    return {"seed": seed, "offset": offset, "mapping": mapping, "first": first,
            "ratio": statistics.median(pair[1] / pair[0] for pair in durations.values()), "observations": rows}


def run(args, work):
    products = Products(args.built.resolve(), work)
    controls = products.controls(args.full)
    result = {"case": CASE, "unit": "ns for a calibrated batch of whole native calls", "controls": {}}
    for seed in SEEDS if args.full else SEEDS[:1]:
        path = HERE.parent / "evidence/stdlib/text/split-policies" / f"xeon-{seed}.json.gz"
        with gzip.open(path, "rt") as stream:
            calls = json.load(stream)["results"][CASE]["calls_per_sample"]
        for name, (left, right) in controls.items():
            mappings = [("remap", 0)]
            if args.full and name in ("stock", "identical-before", "identical-after"):
                mappings += [("resident", 0), ("resident", 1)]
            records = result["controls"].setdefault(name, [])
            for mapping, first in mappings:
                for offset in (0, 16, 48) if args.full else (0,):
                    for _ in range(3 if args.full else 1):
                        records.append(measurement(products, left, right, seed, calls, 12 if args.full else 6,
                                                   offset, mapping, first))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--built", type=Path, required=True, help="normal native check output with build.json")
    parser.add_argument("--cpu", type=int, help="pin the process to one Linux CPU")
    parser.add_argument("--full", action="store_true", help="both seeds, three offsets, mapping orders and all interventions")
    parser.add_argument("--out", type=Path, help="write complete raw observations")
    args = parser.parse_args()
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    with tempfile.TemporaryDirectory(prefix="vive-utf8-layout-") as folder:
        result = run(args, Path(folder))
    if args.out:
        args.out.write_text(json.dumps(result, separators=(",", ":")) + "\n")
    print(json.dumps({name: round(statistics.median(x["ratio"] for x in runs), 4)
                      for name, runs in result["controls"].items()}, indent=2))


if __name__ == "__main__":
    main()
