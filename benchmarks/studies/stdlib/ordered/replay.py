"""Replay bounded historical BTree iterator and owner traces, with optional Callgrind counts."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[4]


def run(*argv, stdin=None):
    # The trace can fill both stdin and stdout pipes on macOS.
    with tempfile.TemporaryFile(mode="w+", encoding="utf-8") as tape:
        tape.write(stdin or "")
        tape.seek(0)
        result = subprocess.run([str(a) for a in argv], stdin=tape, text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError((argv, result.stderr, result.stdout[-400:]))
    return result.stdout


def module(name, source):
    spec = importlib.util.spec_from_file_location(name, source)
    loaded = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loaded)
    return loaded


def export(args, source, procedure, symbol, unit):
    unit.write_text(run(args.compiler, "export", source, procedure, symbol))


def iterator(args, work, issuer):
    source = ROOT / "core/bench/btree-iteration"
    sys.path.insert(0, str(source))
    import check
    import profile
    projected = args.history == "projection"
    units = []
    for name, program in zip(("map", "set"), check.subjects(work, projected), strict=True):
        procedure = name + "_trace"
        unit = work / (procedure + ".c")
        export(args, issuer.entry(procedure, program), procedure, "vive_" + procedure, unit)
        units.append(unit)
    cc = [args.cc, "-O2", "-std=c11", "-I", issuer.runtime]
    native, stock = work / "native", work / "stock"
    run(*cc, "-include", source / "trace.h", *units, source / "caller.c", "-o", native)
    run(args.rustc, "--edition=2021", "-O", source / "stock.rs", "-o", stock)
    rows = [(name, row) for name, row in profile.inputs()
            if name.split("-", 1)[1] in ("empty", "forward", "independent", "exhausted")]
    histories = [row for _, row in rows]
    pilot = run(native, stdin=check.tape(histories)).splitlines()
    denied = []
    for (name, (mode, fork, _, keys, ops)), line in zip(rows, pilot, strict=True):
        if name.endswith("-forward"):
            denied.extend((mode, fork, i, keys, ops) for i in range(int(line.split()[2])))
    replay = histories + denied
    oracle = [(mode + 2 * projected, fork, deny, keys, ops) for mode, fork, deny, keys, ops in replay]
    actual = run(native, stdin=check.tape(replay)).splitlines()
    expected = run(stock, stdin=check.tape(oracle)).splitlines()
    counts = dict(histories=len(histories), refused_builds=0, refused_clones=0, allocation_attempts=0)
    for (mode, fork, deny, keys, ops), line, gold in zip(replay, actual, expected, strict=True):
        ok, written, attempts, frame = line.split()
        output = bytes.fromhex(frame)
        counts["allocation_attempts"] += int(attempts)
        if ok == "0":
            assert deny >= 0 and int(written) == check.MAX and output == bytes([165]) * len(output)
            counts["refused_builds"] += 1
        else:
            cloned = int.from_bytes(output[:8], "little")
            assert cloned in (0, 1) and int(written) == len(output) and frame == gold.split()[1-cloned]
            counts["refused_clones"] += 1-cloned
    assert counts["refused_builds"] and counts["refused_clones"]
    if args.instructions:
        lib = work / "rust.a"
        run(args.rustc, "--edition=2021", "--crate-type=staticlib", "-O", source / "cost.rs", "-o", lib)
        for name, flags in (("vive", units), ("rust", ["-DTREE_STOCK", "-DTREE_RUST_OFFSET=" + str(2 * projected), lib, "-lpthread", "-ldl", "-lm"])):
            run(*cc, "-DTREE_INSTRUCTIONS", source / "caller.c", *flags, "-o", work / name)
        instructions = []
        for label, row in rows:
            frames = []
            metrics = {}
            for name in ("vive", "rust"):
                capture = work / (label + "-" + name + ".callgrind")
                out = run("valgrind", "--tool=callgrind", "--instr-atstart=no",
                          "--callgrind-out-file=" + str(capture), work / name, stdin=check.tape([row]))
                ok, extent, _, data = out.split()
                assert ok == "1" and int(extent) == 8 * (len(row[4]) + 1)
                frames.append(data)
                metrics[name] = int(re.search(r"^totals:\s*(\d+)", capture.read_text(), re.M)[1])
            assert frames[0] == frames[1] and min(metrics.values()) > 0
            instructions.append({"shape": label, "guest_instructions": metrics})
        counts["callgrind"] = instructions
    return counts


def mutable(args, work, issuer):
    source = ROOT / "core/bench/btree-mut"
    check = module("mutable_check", source / "check.py")
    export(args, issuer.entry("mutable_image", source / "history.vive"), "mutable_image", "vive_mut_image", work / "unit.c")
    native, stock = work / "native", work / "stock"
    run(args.cc, "-O2", "-std=c11", "-I", work, "-I", issuer.runtime, source / "host.c", "-o", native)
    run(args.rustc, "--edition=2021", "-O", source / "stock.rs", "-o", stock)
    maximum = check.MAX
    cases = [(n, mode, prune, 3 if api in (0, 5) else 0, 2*n if api in (0, 5) else maximum,
              3 if api in (0, 5) else 0, 0xb54d, maximum, api)
             for n, mode, prune in ((0, 0, 0), (9, 0, 1), (23, 1, 0)) for api in range(6)]
    # Inverted included bounds exercise the checked refused-open state.
    cases.append((9, 0, 1, 9, 3, 3, 0xb54d, maximum, 0))
    shapes = sorted({row[:3] for row in cases})
    baseline = [(*shape, 0, maximum, 0, 0, 0, 0, -1) for shape in shapes]
    events = {shape: check.decode(line)[3] for shape, line in
              zip(shapes, check.run([native], baseline).splitlines(), strict=True)}
    expected = check.run([stock], cases).splitlines()
    actual = check.run([native], [(*row, -1) for row in cases]).splitlines()
    counts = dict(histories=len(cases), allocation_attempts=0, replacements=0, refused_replacements=0, refused_bounds=0)
    for row, gold, line in zip(cases, expected, actual, strict=True):
        attempts, ok, image, owners = check.decode(line)
        assert ok and image == list(map(int, gold.split()))
        ids = check.check_conservation(row, image, owners, events[row[:3]])
        counts["allocation_attempts"] += attempts
        counts["replacements"] += len(ids)
        counts["refused_bounds"] += 1 - image[0]
        if ids:
            denied = [(*row, i) for i in ids]
            stopped = [(*row[:7], j, row[8], -1) for j in range(len(ids))]
            failed = check.run([native], denied).splitlines()
            prefixes = check.run([native], stopped).splitlines()
            for j, (failure, prefix) in enumerate(zip(failed, prefixes, strict=True)):
                a, p = check.decode(failure), check.decode(prefix)
                assert a[1:] == p[1:] and a[1] and a[2][1] == j
                check.check_conservation(row, a[2], a[3], events[row[:3]])
                counts["refused_replacements"] += 1
    assert counts["replacements"] and counts["refused_bounds"] and counts["replacements"] == counts["refused_replacements"]
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("history", choices=("iteration", "projection", "mutable"))
    parser.add_argument("--compiler", type=Path, default=os.getenv("NATIVE_C", ROOT / "core/.lake/build/bin/nativeC"))
    parser.add_argument("--cc", default=os.getenv("CC", "clang"))
    parser.add_argument("--rustc", default=os.getenv("RUSTC", "rustc"))
    parser.add_argument("--instructions", action="store_true", help="count original map/set or projection histories with Callgrind on Linux")
    args = parser.parse_args()
    args.compiler = args.compiler.resolve()
    args.cxx = os.getenv("CXX", "clang++")
    if args.history == "mutable" and args.instructions:
        parser.error("mutable histories record allocations and exact owner identities")
    with tempfile.TemporaryDirectory(prefix="vive-btree-history-") as directory:
        work = Path(directory).resolve()
        native_tools = module("btree_native_tools", ROOT / "benchmarks/studies/runtime/common.py")
        issuer = native_tools.Native(args.compiler.parents[3], work, args)
        result = (mutable if args.history == "mutable" else iterator)(args, work, issuer)
    print(json.dumps(dict(history=args.history, rustc=run(args.rustc, "--version").strip(), **result)))


if __name__ == "__main__":
    main()
