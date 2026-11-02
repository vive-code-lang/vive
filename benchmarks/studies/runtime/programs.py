"""Full public ordinary Core entry, including allocation, cleanup and result publication."""
import json
import os
import sys

from common import HISTORY, history, process_sample


def build_entry(b, name, src, controls):
    # The historical observer takes the same runtime rows and release receipts
    # in both compiled Core and the independent walk hosts.
    flags = ["-DVIVE_OBSERVE=1", "-Dmain=__real_main"]
    app = b.object(b.emit(name, [src]), name, flags=flags)
    runtime = controls["runtime"]
    return b.link(name, [app, runtime, controls["clock"]]), b.sizes(app)


def common(b):
    original = HISTORY / "ordinary"
    clock_flags = ["-D__wrap_main=main"]
    if sys.platform == "darwin":
        clock_flags.append("-D_DARWIN_C_SOURCE")  # Expose CLOCK_MONOTONIC_RAW under POSIX feature selection.
    return {"runtime": b.object(b.core / "runtime/runtime.c", "runtime", flags=["-DVIVE_OBSERVE=1"]),
            "clock": b.object(original / "clock.c", "clock", flags=clock_flags)}


def run_calls(exe, argv, repeats):
    p, process_ns = process_sample(exe, argv, {**os.environ, "WALK_REPEATS": str(repeats)})
    return p.stdout.splitlines(), {"calls": repeats, "entry_ns": int(p.stderr), "process_ns": process_ns}


def walk(b):
    source = HISTORY / "ordinary"
    original = history("ordinary_walk", "ordinary/run.py")
    control = common(b)
    flags = ["-Dmain=__real_main", "-DVIVE_OBSERVE=1"]
    host = b.object(source / "host.c", "walk-host", flags=flags)
    programs = {"vive": build_entry(b, "vive", source / "walk.vive", control)}
    for arm, obj in [("cpp", b.object(source / "walk.cpp", "cpp", cpp=True)),
                     ("rust", b.rust_object(source / "walk.rs", "rust"))]:
        exe = b.link(arm, [host, obj, control["runtime"], control["clock"]], cpp=arm == "cpp")
        programs[arm] = exe, b.sizes(obj)
    rows = []
    for shape, (seed, steps, _, argv) in original.CASES.items():
        gold = original.expected(seed, steps, False)
        for arm, (exe, size) in programs.items():
            outputs, result = run_calls(exe, argv, 4 if shape == "short" else 1)
            if any(json.loads(line) != gold for line in outputs):
                raise ValueError(f"{arm}: table walk observations differ on {shape}")
            if shape == "short":
                outputs, _ = run_calls(exe, [*argv, "--allocation-fails"], 1)
                if json.loads(outputs[0]) != original.expected(seed, steps, True):
                    raise ValueError(f"{arm}: allocator refusal changed the observable frame")
            rows.append(dict(shape=shape, implementation=arm, steps=steps,
                             object=size, executable=b.sizes(exe), **result))
    return rows


def collections(b):
    source = HISTORY / "collections"
    original = history("word_collections", "collections/run.py")
    control = common(b)
    cpp = b.object(source / "containers.cpp", "collections-cpp", cpp=True)
    rust = b.rust_library(source / "containers.rs", "collections-rust")
    rows = []
    for kind in original.CASES:
        programs = {"vive": build_entry(b, kind, original.source(b.out, kind), control)}
        flags = ["-Dmain=__real_main", "-DCASE=run_" + kind]
        driver = b.object(source / "ref_main.c", kind + "-host", flags=flags)
        for arm, obj in [("cpp", cpp), ("rust", rust)]:
            programs[arm] = (b.link(kind + "-" + arm, [driver, obj, control["clock"]], cpp=arm == "cpp"), None)
        for n, argv, calls in [(32, [], 4), (65536, ["--branch-false"], 1)]:
            gold = original.oracle(kind, n)
            for arm, (exe, size) in programs.items():
                outputs, result = run_calls(exe, argv, calls)
                for output in outputs:
                    if arm == "vive":
                        frame = json.loads(output)
                        words = [r["word"] for r in frame["rows"] if r["word"] is not None]
                        if frame["status"] != "ok" or words != [gold] or any(
                                r["receipts"] != list(reversed(range(r["next"]))) or r["saved"]
                                for r in frame["rows"]):
                            raise ValueError(f"Core {kind} left a live frame or returned the wrong digest")
                    elif int(output) != gold:
                        raise ValueError(f"{arm} {kind} returned the wrong digest")
                rows.append(dict(collection=kind, elements=n, implementation=arm, object=size, **result))
    return rows
