"""Compare a fresh word snapshot with an exclusive reusable snapshot on the same inputs."""
import csv
import os
import sys

from .common import ROOT, run, select_core


def study(out, args):
    core = select_core(args)
    src = ROOT / "core/bench/defradb-ordering/ordering.vive"
    base = ROOT / "benchmarks/cases/ports/defradb/db_ordering"
    cc, cxx, rustc = (os.environ.get(k, default) for k, default in
                      (("CC", "clang"), ("CXX", "clang++"), ("RUSTC", "rustc")))
    flags = ["-O3", "-march=native", "-I", core / "runtime"]
    objects = []
    for entry, options in (("vive_fresh", []), ("vive_workspace", ["--workspace-root", "vive_workspace"])):
        source = out / (entry + ".c")
        source.write_text(run(core / ".lake/build/bin/nativeC", "export", src, "can_be_ordered_by_index",
                              entry, *options))
        obj = source.with_suffix(".o")
        run(cc, *flags, "-std=c11", "-c", source, "-o", obj)
        objects.append(obj)
    run(cxx, *flags, "-std=c++17", "-DVIVE_BENCH_WORKSPACE", "-c", base / "baseline.cpp", "-o", out / "cpp.o")
    run(rustc, "--edition=2021", "--crate-type=staticlib", "--cfg", "vive_bench_workspace",
        "-Copt-level=3", "-Ctarget-cpu=native", "-Cpanic=abort", base / "baseline.rs", "-o", out / "rust.a")
    binary = out / "workspace"
    run(cc, *flags, "-std=c11", base / "workspace_clock.c", core / "runtime/runtime.c", base / "copy.c",
        *objects, out / "cpp.o", out / "rust.a", "-pthread", "-lm", *([] if sys.platform == "darwin" else ["-ldl"]),
        "-o", binary)
    arms = ("vive-fresh", "cpp-fresh", "rust-fresh", "vive-reused", "cpp-reused", "rust-reused")
    rows = csv.reader(run(binary, str(args.samples), str(args.calls)).splitlines())
    observations = [{"fields": int(n), "arm": arms[int(a)], "repeat": int(r),
                     "calls": args.calls, "elapsed_ns": int(t)} for n,a,r,t in rows]
    if args.workspace_go:
        go = out / "workspace-go"
        run("go", "build", "-o", go, base / "workspace.go")
        cases = [(r["fields"], r["repeat"]) for r in observations if r["arm"] == "vive-reused"]
        inputs = "".join(f"{n} {args.calls}\n" for n, _ in cases)
        totals = run(go, input=inputs).splitlines()
        for (n, repeat), line in zip(cases, totals, strict=True):
            ns, accepted = map(int, line.split())
            if accepted != args.calls // 4 * 3 + sum((1, 2, 0)[:args.calls % 4]):
                raise ValueError("Go returned a different ordering decision total")
            observations.append(dict(fields=n, arm="go-reused", repeat=repeat, calls=args.calls,
                                     elapsed_ns=ns))
    return {"observations": observations,
            "scope": "Every call takes a private snapshot. Reused arms each own a warmed workspace. "
                     "Forward, reverse, first-name and last-name rejections have equal weight."}

