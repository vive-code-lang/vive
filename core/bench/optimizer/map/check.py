"""Check the reserved Rust table against Vive's release bytes and the collection oracle."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE.parents[3])]
from containers import CFLAGS, MASK, RUSTFLAGS, WORK, oracle, run, source
from core.bench.collections import check as collections_check


def output(*args, data=None, dump=None):
    env = os.environ if dump is None else {**os.environ, "MAP_DUMP": str(dump)}
    return subprocess.check_output(args, text=True, input=data, env=env)


def build(compiler, runtime, out):
    cc = ["clang", *CFLAGS, "-std=c11", "-I", runtime, "-I", out]
    link = ["-Wl,--gc-sections,--wrap=vive_release", "-pthread", "-ldl", "-lm"]
    run(*cc, "-c", runtime / "runtime.c", "-o", out / "runtime.o")
    run(*cc, "-c", HERE / "snapshot.c", "-o", out / "snapshot.o")
    run(*cc, "-DSNAPSHOT_MAIN", "-c", HERE / "snapshot.c", "-o", out / "driver.o")

    emitted = output(compiler, source(out, "map_reserved"))
    (out / "collection.c").write_text(emitted)
    entry = re.search(r"bool ok = (procedure_\d+)\(rows, words\)", emitted)[1]
    slots = re.search(r"uint64_t words\[(\d+)\];", emitted)[1]
    mask = re.search(r"char yes\[\] = \{([^}]+)\}", emitted)[1].split(", ")
    digest, = (i for i, bit in enumerate(mask) if bit == "1")
    run(*cc, "-DVIVE_COLLECTION", f"-DENTRY={entry}", f"-DSLOTS={slots}", f"-DDIGEST={digest}",
        "-c", WORK / "collection-adapter.c", "-o", out / "vive.o")
    run(*cc, "-c", HERE / "adapter.c", f"-DSLOTS={slots}", "-o", out / "rust.o")
    run("rustc", *RUSTFLAGS, HERE / "map.rs", "-o", out / "libmap.a")
    for name, objects in [("vive", [out / "vive.o"]), ("rust", [out / "rust.o", out / "libmap.a"])]:
        run("clang", out / "driver.o", *objects, out / "runtime.o", *link, "-o", out / name)
    run("rustc", *(flag for flag in RUSTFLAGS if not flag.startswith("--crate-type")),
        HERE / "trace.rs", f"-Clink-arg={out / 'rust.o'}", f"-Clink-arg={out / 'runtime.o'}",
        "-Clink-arg=-pthread", "-o", out / "trace")
    return cc, link


def check_lifecycle(out):
    for n, words in [(32, 144), (65536, 294912)]:
        digest = oracle("map_reserved", n)
        snapshots = []
        for lang in ("vive", "rust"):
            dump = out / f"{lang}-{n}.cells"
            assert output(out / lang, str(n), "0", dump=dump).strip() == f"1 {digest}"
            snapshots.append(dump.read_bytes())
            assert output(out / lang, str(n), "1", dump=dump).strip() == f"0 {MASK}"
        assert len(snapshots[0]) == words * 8 and snapshots[0] == snapshots[1], n
        print(f"{n} keys: digest {digest}, allocation refusal, {words} identical released words")


class MatchedTrace(collections_check.Trace):
    """Feed each model operation to both the existing Vive trace and the Rust driver."""
    def __init__(self, *args, capacity):
        super().__init__(*args, capacity=capacity)
        self.inputs = [str(capacity)]
        self.answers = []

    def call(self, op, *, expect=True, result=None, **args):
        words = [str(args[k]) for k in ("key", "value") if k in args]
        self.inputs.append(" ".join([op, *words]))
        answer = "ok" if result is None else f"ok {result}"
        self.answers.append(answer if expect else "err")
        super().call(op, expect=expect, result=result, **args)

    def source(self):
        return super().source(), "\n".join(self.inputs) + "\n", self.answers


def same_fingerprint(root):
    t = MatchedTrace(root, "hash_map", "map_with_capacity", capacity=12)
    hashes = ((k, collections_check.mix(k)) for k in range(6000))
    keys = [k for k, h in hashes if h & 1 == 0 and h >> 57 == 0][:13]
    model = {k: k * 101 + 7 for k in keys[:10]}
    for k, v in model.items():
        t.call("map_put", key=k, value=v)
    for k in keys[:11]:
        t.call("map_get", key=k, expect=k in model, result=model.get(k))
    model[keys[8]] = MASK
    t.call("map_put", key=keys[8], value=MASK)
    for k in (keys[0], keys[9]):
        t.call("map_erase", key=k, result=model.pop(k))
    model[keys[10]] = 19
    t.call("map_put", key=keys[10], value=19)
    for k in keys:
        t.call("map_get", key=k, expect=k in model, result=model.get(k))
    t.call("map_len", result=len(model))
    return t.source()


def swar_borrow(root):
    # A zero byte followed by a difference of one flags both lanes during SWAR subtraction.
    t = MatchedTrace(root, "hash_map", "map_with_capacity", capacity=12)
    keys = [(k, collections_check.mix(k)) for k in range(1000)]
    a, missing = [k for k, h in keys if h & 1 == 0 and h >> 57 == 0][:2]
    b = next(k for k, h in keys if h & 1 == 0 and h >> 57 == 1)
    t.call("map_put", key=a, value=42)
    t.call("map_put", key=b, value=43)
    t.call("map_get", key=missing, expect=False)
    t.call("map_get", key=a, result=42)
    t.call("map_get", key=b, result=43)
    return t.source()


def check_traces(compiler, out, cc, link):
    cases = [("same-fingerprint", same_fingerprint), ("swar-borrow", swar_borrow),
             ("group-churn", collections_check.group_churn), ("full-probe-cycle", collections_check.full_probe_cycle)]
    operations = 0
    for name, make in cases:
        # Reuse the collection suite's churn and full-cycle sequences verbatim.
        with patch.object(collections_check, "Trace", MatchedTrace):
            vive, inputs, expected = make(out)
        program = out / (name + ".vive")
        program.write_text(vive)
        assert json.loads(output(compiler, "reference", program))["status"] == "ok", name
        c, exe = out / (name + ".c"), out / name
        c.write_text(output(compiler, program))
        run(*cc, c, out / "snapshot.o", out / "runtime.o", *link, "-o", exe)
        orig, matched = out / (name + "-vive.cells"), out / (name + "-rust.cells")
        output(exe, dump=orig)  # The generated trace checks every return edge and value.
        assert output(out / "trace", data=inputs, dump=matched).splitlines() == expected, name
        raw = matched.read_bytes()
        assert orig.read_bytes() == raw, name
        if name == "same-fingerprint":
            assert int.from_bytes(raw[8:16], "little") == 1  # One live displaced key.
        if name == "swar-borrow":
            assert int.from_bytes(raw[:8], "little") == 0x8180  # Adjacent tagged lanes.
        operations += len(expected)
    print(f"{len(cases)} collision/churn traces: {operations} matching operations and backing arrays")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--compiler", type=Path, required=True)
    cli.add_argument("--runtime", type=Path, required=True)
    cli.add_argument("--out", type=Path, required=True)
    args = cli.parse_args()
    compiler, runtime, out = (p.resolve() for p in (args.compiler, args.runtime, args.out))
    out.mkdir(parents=True, exist_ok=True)
    cc, link = build(compiler, runtime, out)
    check_lifecycle(out)
    check_traces(compiler, out, cc, link)


if __name__ == "__main__":
    main()
