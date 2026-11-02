"""Replay the marked operation in the original prepared vector fixtures."""
import argparse
import json
import os
from pathlib import Path
import platform
import re
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
BENCH = ROOT / "core/bench"
MASK = (1 << 64) - 1
FAMILIES = {"flatten": "vector-flatten", "splice": "vector-splice",
            "clone": "clone-from-slice", "extend": "vector-extend-within", "resize": "sequence-resize",
            "octet-append": "owned-octets", "octet-search": "utf8-mutate", "octet-collections": "owned-octets"}
MARKERS = """private foreign trusted nounwind proc begin_region c vive_region_begin in tag:word ok = err =
private foreign trusted nounwind proc end_region c vive_region_end in tag:word ok = err ="""


def run(argv, **kwargs):
    proc = subprocess.run(list(map(str, argv)), text=True, capture_output=True, **kwargs)
    if proc.returncode:
        raise RuntimeError(f"{' '.join(map(str, argv))}\n{proc.stderr or proc.stdout}")
    return proc


def fold(seed, factor, values):
    for value in values:
        seed = (seed * factor + value) & MASK
    return seed


def installed_core():
    local = ROOT / "core"
    if (local / ".lake/build/bin/nativeC").is_file():
        return local
    common = run(["git", "-C", ROOT, "rev-parse", "--path-format=absolute", "--git-common-dir"]).stdout.strip()
    return Path(common).parent / "core"


def expose_worker(unit, name):
    # The retained cost studies toggle Callgrind at the worker symbol. Resolve
    # that worker from the marked checked call so its numbering can change.
    bodies = dict(re.findall(r"^static inline bool (vv_p_\d+)\([^;\n]*\) \{(.*?)^\}", unit, re.M | re.S))
    begin, = [symbol for symbol, body in bodies.items() if "vive_region_begin(" in body]
    end, = [symbol for symbol, body in bodies.items() if "vive_region_end(" in body]
    caller, = [body for body in bodies.values() if f"if ({begin}(" in body and f"if ({end}(" in body]
    between = caller.split(f"if ({begin}(", 1)[1].split(f"if ({end}(", 1)[0]
    worker, = re.findall(r"if \((vv_p_\d+)\(", between)
    signature = "static inline bool " + worker + "("
    assert unit.count(signature) == 2, worker
    unit = unit.replace(signature, "__attribute__((noinline)) bool " + name + "(")
    return re.sub(r"\b" + worker + r"\(", name + "(", unit)


class Build:
    def __init__(self, out, args):
        self.out, self.core = out, args.core.resolve()
        self.instructions = args.instructions
        self.storage_entry = "import storage" in (self.core / "std/bit_reader_le.vive").read_text().splitlines()
        self.cc = os.environ.get("CC", "clang")
        self.cxx = os.environ.get("CXX", "clang++")
        self.rust = os.environ.get("RUSTC", "rustc")
        self.c_target = ["-march=x86-64-v3"] if args.x86_64_v3 else []
        self.rust_target = ["-Ctarget-cpu=x86-64-v3"] if args.x86_64_v3 else []
        flags = ["-DREGION_CHECK"] if args.check_only else ["-DREGION_INSTRUCTIONS"] if args.instructions else []
        if args.instructions and args.study in ("extend", "resize", "octet-collections"):
            flags.append("-DREGION_SYMBOL")
        self.meter = self.object(HERE / "region_meter.c", out / "meter.o", flags)

    def object(self, src, out, flags=(), cpp=False):
        compiler = self.cxx if cpp else self.cc
        standard = "-std=c++20" if cpp else "-std=c11"
        run([compiler, "-O3", *self.c_target, standard, "-I", self.core / "runtime", *flags, "-c", src, "-o", out])
        return out

    def export(self, src, proc, symbol, worker=None):
        c = src.parent / (symbol + ".c")
        if not src.is_relative_to(self.out):
            c = self.out / (symbol + ".c")
        issuer = self.core / ".lake/build/bin/nativeC"
        entry = src
        if self.storage_entry:
            entry = c.with_name(symbol + "-entry.vive")
            entry.write_text(f"import storage\nimport {os.path.relpath(src, entry.parent)}\n")
        unit = run([issuer, "export", entry, proc, symbol, "--trust-foreign-module", src]).stdout
        c.write_text(expose_worker(unit, worker) if worker else unit)
        return self.object(c, c.with_suffix(".o"))

    def rust_archive(self, src, archive, cfg):
        args = [a for flag in cfg for a in ("--cfg", flag)]
        run([self.rust, "--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Cpanic=abort",
             *self.rust_target, *args, src, "-o", archive])
        return archive

    def link(self, objects, exe):
        run([self.cxx, *objects, "-lm", "-ldl", "-pthread", "-o", exe])
        return exe


def conversions(build, kind):
    folder = BENCH / FAMILIES[kind]
    proc, symbol = ("measure_flatten", "vive_measure_flatten") if kind == "flatten" else ("splice_words", "vive_splice_words")
    obj = build.export(folder / "measure.vive", proc, symbol)
    run(["ar", "rcs", build.out / "libmarked.a", obj, build.meter])
    exe = build.out / "convert"
    run([build.rust, "--edition=2024", "-Copt-level=3", *build.rust_target, folder / "measure.rs", "-L", build.out,
         "-l", "static=marked", "-o", exe])
    for n in ((0, 16, 4096) if kind == "flatten" else (16, 4096)):
        if kind == "flatten":
            for width in (0, 1, 3, 8):
                length = n * width
                digest = fold(2 * length, 33, (i * 5 + 11 for i in reversed(range(length))))
                yield f"width-{width}-{n}", digest, {a: [exe, a, width, n] for a in ("vive", "rust")}
        else:
            mid, quarter = n//2, n//4
            for label, lo, hi, added in [
                    ("front-one", 0, 1, 1), ("middle-one", mid, mid+1, 1), ("back-one", n-1, n, 1),
                    ("remove-middle", quarter, mid, 1), ("grow-middle", mid, mid+1, quarter),
                    ("equal-half", quarter, n-quarter, mid), ("insert-middle", mid, mid, quarter),
                    ("remove-suffix", n-quarter, n, 0), ("replace-all", 0, n, n)]:
                removed = fold(7, 33, range(lo+1, hi+1))
                final = [*range(1, lo+1), *range(4*n, 4*n+added), *range(hi+1, n+1)]
                yield f"{label}-{n}", fold(removed, 33, reversed(final)), {a: [exe, a, n, lo, hi, added] for a in ("vive", "rust")}


def clone(build):
    folder = BENCH / FAMILIES["clone"]
    render = runpy.run_path(str(folder / "fixture.py"))["render"]
    rust = build.rust_archive(folder / "cost.rs", build.out / "clone-rust.a", [])
    cpp = build.object(folder / "cost.cpp", build.out / "clone-cpp.o", cpp=True)
    # The original C driver supplies setup, result verification and the ABI.
    # Route the controls' marker calls to our wall/Callgrind observer.
    renamed = ["-Dclone_clock_start=original_clock_start", "-Dclone_clock_stop=original_clock_stop"]
    if platform.system() == "Darwin":
        renamed.append("-DCLOCK_MONOTONIC_RAW=CLOCK_MONOTONIC")
    driver = build.object(folder / "cost.c", build.out / "clone-driver.o", renamed)
    checked_driver = build.object(folder / "cost.c", build.out / "clone-checked-driver.o", [*renamed, "-DVIVE_CLONE"])
    controls = {a: build.link([driver, body, build.meter], build.out / ("clone-" + a)) for a, body in [("rust", rust), ("cpp", cpp)]}
    for interface in ("cursor", "borrowed"):
        directory = build.out / interface
        directory.mkdir(exist_ok=True)
        shutil.copyfile(HERE.parent / "std_vector_clone_borrowed_word/word_item.vive", directory / "word_item.vive")
        objects = []
        for payload in ("word", "held"):
            text = render(directory, borrowed=interface == "borrowed", word=payload == "word", clocks=MARKERS)
            anchor = "  buffer.len n dest" if interface == "borrowed" else "  call slice_clone_from<"
            text = text.replace(anchor, "  call begin_region mode else mismatch\n" + anchor, 1)
            text = text.replace("done:\n  return ok\nend", "done:\n  call end_region mode -> timed timed\ntimed:\n  return ok\nend", 1)
            src = directory / (payload + ".vive")
            src.write_text(text)
            objects.append(build.export(src, "clone_case", "vive_clone_" + payload))
        executables = dict(controls, vive=build.link([checked_driver, *objects, build.meter], directory / "checked"))
        for mode, payload in enumerate(("word", "owner-reuse", "owner-replace")):
            for label, n, lo, hi in [("empty", 0, 0, 0), ("short", 16, 2, 14),
                                     ("whole", 256, 0, 256), ("inside", 256, 64, 192)]:
                source = list(range(1000, 1000+hi-lo))
                dest = [*range(2000, 2000+lo), *source, *range(2000+hi, 2000+n)]
                digest = fold(17, 131, [*dest, *source])
                yield f"{interface}-{payload}-{label}", digest, {a: [e, n, lo, hi, mode, 1] for a,e in executables.items()}


def prepare_mutation(build, kind, collection, payload):
    folder = BENCH / FAMILIES[kind]
    work = build.out / (collection + "-" + payload)
    work.mkdir(exist_ok=True)
    fixture = runpy.run_path(str(folder / "client.py"))["fixture"]
    if kind == "extend":
        src = fixture(work, payload, direct_words=payload == "word")
        anchor = "  call extend_work vec first stop else discard"
        proc, symbol, cfg, flags = "within_trace", "vive_within", ["clock"], ["-DWITHIN_CLOCK"]
    else:
        src = fixture(work, collection, payload, interrupt=False, repeated_words=payload == "word")
        anchor = "  call resizing seq target stop method phase calls else discard"
        proc, symbol, cfg, flags = "resize_trace", "vive_resize", ["vive_clock"], ["-DVIVE_CLOCK"]
        if collection == "deque":
            cfg.append("ring")
            flags.append("-DRING")
    if payload == "owner":
        cfg.append("owned")
        flags.append("-DOWNED")
    body = src.read_text().replace("\n\n", "\n" + MARKERS + "\n\n", 1)
    assert body.count(anchor) == 1, (kind, anchor)
    src.write_text(body.replace(anchor, "  call begin_region n else discard\n" + anchor + "\n  call end_region n else discard"))
    worker = "within_work" if kind == "extend" else "resize_work"
    objects = {"vive": build.export(src, proc, symbol, worker), "rust": build.rust_archive(folder / "cost.rs", work / "stock.a", cfg),
               "cpp": build.object(folder / "cost.cpp", work / "stock.o", flags, cpp=True)}
    driver = build.object(folder / "cost.c", work / "driver.o")
    return {arm: build.link([driver, obj, build.meter], work / arm) for arm, obj in objects.items()}


def mutations(build, kind):
    n = 256
    for collection in (("vector",) if kind == "extend" else ("vector", "deque")):
        for payload in ("word", "owner"):
            executables = prepare_mutation(build, kind, collection, payload)
            if kind == "extend":
                for op, label, first, stop in [(0, "empty", n, n), (1, "one-spare", n//2, n//2+1),
                        (2, "middle-spare", n//4, 3*n//4), (3, "middle-relocate", n//4, 3*n//4),
                        (4, "whole-relocate", 0, n)]:
                    values = [*range(n), *range(first, stop)]
                    yield f"{payload}-{label}", fold(len(values), 257, values), {a: [e, n, op] for a,e in executables.items()}
            else:
                for method in (0, 1):
                    for label, cap, target in [("spare", 2*n+2, n+n//2), ("grow", n, n+n//2),
                                              ("shrink", n, n//2), ("same", n, n)]:
                        calls = max(target-n, 0) if method else 0
                        values = [i if i<n else 50001+i-n if method else 60000 for i in range(target)]
                        digest = fold((target<<32) | (calls<<3) | 1, 257, values)
                        pivot = n//4 if collection == "deque" else 0
                        yield f"{collection}-{payload}-{('seed','generate')[method]}-{label}", digest, {
                            a: [e, n, cap, pivot, target, method] for a,e in executables.items()}


def observe(command, digest, args, trace):
    prefix = []
    if args.instructions:
        scope = ["--instr-atstart=no"]
        if args.study in ("extend", "resize"):
            symbol = "within_work" if args.study == "extend" else "resize_work"
            scope = ["--collect-atstart=no", "--toggle-collect=" + symbol]
        prefix = ["valgrind", "--tool=callgrind", *scope, "--callgrind-out-file=" + str(trace)]
    proc = run([*prefix, *command])
    if args.study == "octet-collections":
        written, encoded = proc.stdout.split()
        frame = (int(written), bytes.fromhex(encoded))
    else:
        frame = tuple(map(int, proc.stdout.split()))
    if digest is not None:
        assert frame[0] == digest, (command, digest, proc.stdout)
    match = re.search(r"^vector-region (\d+) (\d+) (\d+)$", proc.stderr, re.M)
    assert match and match.groups()[:2] == ("1", "1"), (command, proc.stderr)
    if args.instructions:
        instructions = int(re.search(r"^totals: (\d+)", trace.read_text(), re.M)[1])
        if not instructions:
            raise ValueError(f"Callgrind collected no instructions for {command}")
        if args.study == "octet-collections":
            assert instructions == int(re.search(r"Collected\s*:\s*(\d+)", proc.stderr)[1])
        return {"guest_instructions": instructions}, frame
    return ({} if args.check_only else {"elapsed_ns": int(match[3])}), frame


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("study", choices=FAMILIES)
    cli.add_argument("--core", type=Path, default=installed_core(), help="Core checkout with nativeC built")
    cli.add_argument("--out", type=Path, help="keep generated executables, raw profiles and report")
    cli.add_argument("--rounds", type=int, default=6, help="balanced elapsed-time rounds per input")
    cli.add_argument("--x86-64-v3", action="store_true", help="use the archived Clang/Rust target on compatible x86-64 hardware")
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--check-only", action="store_true", help="qualify outputs and markers with the clock disabled")
    mode.add_argument("--instructions", action="store_true", help="count the marked operation with Linux Valgrind/Callgrind")
    args = cli.parse_args()
    if args.rounds < 1:
        cli.error("--rounds must be positive")
    if args.x86_64_v3 and platform.machine().lower() not in ("x86_64", "amd64"):
        cli.error("--x86-64-v3 requires compatible x86-64 hardware")
    if args.instructions and (platform.system() != "Linux" or not shutil.which("valgrind")):
        cli.error("--instructions needs Linux Valgrind and its callgrind.h development header")
    with tempfile.TemporaryDirectory(prefix="vive-vector-region-") as scratch:
        out = args.out.resolve() if args.out else Path(scratch)
        out.mkdir(parents=True, exist_ok=True)
        build = Build(out, args)
        if args.study in ("flatten", "splice"):
            cases = conversions(build, args.study)
        elif args.study == "clone":
            cases = clone(build)
        elif args.study.startswith("octet-"):
            octets = runpy.run_path(str(HERE / "octet_regions.py"))
            cases = octets["octet_cases"](ROOT, build, args.study)
        else:
            cases = mutations(build, args.study)
        rows = []
        for name, digest, commands in cases:
            names = list(commands)
            samples = []
            checked_frame = None
            for block in range(1 if args.check_only or args.instructions else args.rounds):
                rotation = (block // 2) % len(names)
                order = names[rotation:] + names[:rotation]
                if block % 2:
                    order.reverse()
                for arm in order:
                    trace = out / (name + "-" + arm + ".callgrind")
                    reading, frame = observe(commands[arm], digest, args, trace)
                    if digest is None:
                        # The original octet clients check every output byte and print
                        # the public length/capacity or search result plus full digest.
                        if checked_frame is None:
                            checked_frame = frame
                        assert frame == checked_frame, (name, arm, frame, checked_frame)
                    samples.append(dict(block=block, arm=arm, **reading))
            row = dict(case=name, digest=digest, samples=samples)
            if checked_frame is not None:
                row["result"], row["digest"] = checked_frame
                if args.study == "octet-collections":
                    row["digest"] = fold(row["result"], 257, checked_frame[1])
            rows.append(row)
        source = str((BENCH / FAMILIES[args.study]).relative_to(ROOT))
        status = run(["git", "-C", ROOT, "status", "--porcelain", "--", source, "core/std",
                      "benchmarks/cases/stdlib/vectors/std_vector_common", "benchmarks/cases/stdlib/vectors/std_vector_clone_borrowed_word"])
        result = dict(study=args.study, source=source, source_dirty=bool(status.stdout),
                      mode="check" if args.check_only else "instructions" if args.instructions else "elapsed",
                      source_revision=run(["git", "-C", ROOT, "rev-parse", "HEAD"]).stdout.strip(),
                      compiler_checkout_revision=run(["git", "-C", build.core, "rev-parse", "HEAD"]).stdout.strip(),
                      compiler=run([build.cc, "--version"]).stdout.splitlines()[0],
                      rustc=run([build.rust, "--version"]).stdout.strip(),
                      machine=platform.machine(), target="x86-64-v3" if args.x86_64_v3 else "toolchain default", rows=rows)
        if args.study.startswith("octet-"):
            result["subjects"] = {arm: f"{revision}:{source}" for arm, revision, source in octets["SUBJECTS"][args.study]}
        print(json.dumps(result, indent=2))
        if args.out:
            (out / "report.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
