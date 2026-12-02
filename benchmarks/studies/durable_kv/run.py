#!/usr/bin/env python3
"""Build, validate and time the native Vive, Clang C++ and Rust durable KV services."""
import argparse
import json
import os
from pathlib import Path
import platform
import re
import shutil
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
import threading
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(HERE), str(ROOT)]
from benchmarks.process_memory import RssLauncher
from correctness import check
from measure import measure

ARMS = ("vive", "clang", "rust")


def save(path, result):
    path.write_text(json.dumps(result, indent=2, default=str)+"\n")


def output(*argv):
    return subprocess.check_output(argv, cwd=ROOT, text=True).strip()


def environment(args):
    cpu = output("sysctl", "-n", "machdep.cpu.brand_string") if sys.platform == "darwin" else next(
        (line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
         if line.startswith("model name")), platform.processor())
    if (ROOT / "revision").is_file():
        revision = (ROOT / "revision").read_text().strip()
    elif (ROOT / ".git").exists():
        revision = output("git", "rev-parse", "HEAD")
    else:
        revision = None
    return dict(system=platform.platform(), cpu=cpu, revision=revision,
                data_filesystem=output("df", "-P", args.data_dir), config=vars(args),
                deployment=os.getenv("MACOSX_DEPLOYMENT_TARGET"), compiler=os.getenv("VIVE_PACKAGE_CORE"))


def observe_build(launcher, cmd, dest):
    # Sample only the compiler process group. Its native launcher also reports
    # wait4's high-water mark, independently of the sample interval.
    finished = threading.Event()
    samples = []

    def memory(group):
        while not finished.is_set():
            rows = output("ps", "-axo", "pgid=,pid=,rss=").splitlines()
            samples.append(sum(int(rss) for pgid, pid, rss in map(str.split, rows)
                               if pgid == group and pid != group) * 1024)
            finished.wait(0.05)

    command = [str(p) for p in cmd]
    start = time.perf_counter_ns()
    with subprocess.Popen(launcher.command(command), cwd=ROOT, start_new_session=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as p:
        sampler = threading.Thread(target=memory, args=(str(p.pid),))
        sampler.start()
        try:
            stdout, stderr = p.communicate()
            wall_ns = time.perf_counter_ns() - start
        finally:
            finished.set()
            sampler.join()
    dest.with_suffix(".stdout").write_text(stdout)
    dest.with_suffix(".stderr").write_text(stderr)
    if p.returncode:
        raise RuntimeError(f"{dest.name} build exited {p.returncode}\n{stderr}")
    return dict(command=command, status=p.returncode, wall_ns=wall_ns, peak_rss_bytes=launcher.peak_bytes(),
                sampled_group_peak_bytes=max(samples, default=0), samples=len(samples))


def pack_dependencies(project, cc, cache):
    # In dependency order. Delete each source before admitting its consumers.
    for name in ("wire", "index", "journal"):
        source = project / name
        subprocess.run([ROOT/"vive", "package", "pack", source, "--cc", cc,
                        "--no-summaries", "--cache", cache, "-o", project/f"{name}.vpkg"],
                       check=True, stdout=subprocess.DEVNULL)
        shutil.rmtree(source)
        for manifest in project.glob("*/vive.toml"):
            manifest.write_text(manifest.read_text().replace(
                f'path = "../{name}"', f'artifact = "../{name}.vpkg"'))


def build_recipe(args, arm, scratch, dest):
    if arm == "vive":
        shutil.copytree(args.package.parent, scratch/"example", ignore=shutil.ignore_patterns(".vive-build"))
        package = scratch / "example" / args.package.name
        if args.prebuilt_deps:
            pack_dependencies(package.parent, args.cc, scratch/"pack-cache")
        cmd = [ROOT/"vive", "build", package, "--bin", "kv", "--cc", args.cc,
               "--cache", scratch/"cache", "-o", dest]
        return cmd, sorted(package.rglob("*.vive"))
    if arm == "clang":
        source, cmd = "service.cpp", [args.cxx, "-O3", "-std=c++20", "-pthread"]
    else:
        source, cmd = "service.rs", [args.rustc, "--edition=2021", "-O"]
    shutil.copyfile(HERE/source, scratch/source)
    return [*cmd, scratch/source, "-o", dest], [scratch/source]


def edit_poll_interval(sources):
    changed = []
    for path in sources:
        old = path.read_text()
        new = re.sub(r"(\b(?:poll|os_wait_readable)\([^\n]*?\b)100\b", r"\g<1>101", old)
        if new != old:
            changed.append(path.name)
            path.write_text(new)
    if not changed:
        raise ValueError(f"poll interval edit site missing from {sources}")
    return changed


def build(args, launcher):
    dest = args.out / "bin"
    dest.mkdir(exist_ok=True)
    tools = {"vive": args.cc, "clang": args.cxx, "rust": args.rustc}
    versions = {arm: output(tools[arm], "--version") for arm in args.arms}
    rows = []
    phases = ("fresh",) if args.mode == "check" else ("fresh", "unchanged", "edit")
    for block in range(1 if args.mode == "check" else args.build_rounds):
        offset = block % len(args.arms)
        for arm in args.arms[offset:] + args.arms[:offset]:
            with TemporaryDirectory(dir=args.out) as temp:
                work = Path(temp)
                exe = work/"kv"
                cmd, sources = build_recipe(args, arm, work, exe)
                for phase in phases:
                    changed = edit_poll_interval(sources) if phase == "edit" else []
                    name = f"build-{arm}-{block}-{phase}"
                    row = observe_build(launcher, cmd, args.out/name)
                    row.update(arm=arm, block=block, phase=phase, edited=changed, binary_bytes=exe.stat().st_size)
                    if arm == "vive":
                        stats = json.loads((args.out/(name+".stdout")).read_text())
                        row.update(checked=len(stats["checked"]), reused=len(stats["reused"]),
                                   objects=len(stats["objects"]), linked=stats["linked"])
                    if phase == "fresh" and block == 0:
                        shutil.copy2(exe, dest/arm)
                    rows.append(row)
                    print(f"{name}: {row['wall_ns']/1e9:.3f} s", flush=True)
    summary = []
    for arm in args.arms:
        for phase in phases:
            trials = [r for r in rows if r["arm"] == arm and r["phase"] == phase]
            summary.append(dict(arm=arm, phase=phase, **{k:median(t[k] for t in trials)
                           for k in ("wall_ns", "peak_rss_bytes", "sampled_group_peak_bytes", "binary_bytes")}))
    return dict(versions=versions, blocks=rows, medians=summary)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", required=True, type=Path, help="directory for receipts and first fresh binaries")
    p.add_argument("--mode", choices=["all", "build", "check", "run"], default="all")
    p.add_argument("--prebuilt-deps", action="store_true", help="pack and remove the Vive library sources before building the server")
    p.add_argument("--built", type=Path, help="reuse the bin/ directory from a previous build")
    p.add_argument("--against", type=Path, help="cross-replay and time an existing server binary on the same traces")
    p.add_argument("--data-dir", type=Path, help="filesystem for temporary journals (defaults to --out)")
    p.add_argument("--package", type=Path, default=ROOT/"examples/durable-kv/service")
    p.add_argument("--arms", nargs="+", choices=ARMS, default=list(ARMS))
    p.add_argument("--cc", default="clang")
    p.add_argument("--cxx", default="clang++")
    p.add_argument("--rustc", default="rustc")
    p.add_argument("--build-rounds", type=int, default=3)
    p.add_argument("--blocks", type=int, default=6)
    p.add_argument("--workers", type=int, nargs="+", default=[1,4])
    p.add_argument("--workloads", nargs="+", choices=["get","put","mixed"], default=["get","put","mixed"])
    p.add_argument("--get", type=int, default=2048, help="GET hits per client")
    p.add_argument("--put", type=int, default=128, help="durable PUT replacements per client")
    p.add_argument("--mixed", type=int, default=512, help="requests per client, one PUT every eight requests")
    p.add_argument("--keys", type=int, default=256)
    p.add_argument("--bytes", type=int, default=128, help="payload size")
    p.add_argument("--seed", type=int, default=20261121)
    args = p.parse_args()
    args.out = args.out.resolve()
    args.out.mkdir(parents=True, exist_ok=True)
    args.package = args.package.resolve()
    args.data_dir = (args.data_dir or args.out).resolve()
    args.data_dir.mkdir(parents=True, exist_ok=True)
    if args.prebuilt_deps and (args.built or "vive" not in args.arms):
        p.error("--prebuilt-deps requires building the Vive arm")
    if args.mode == "build" and args.built:
        p.error("--mode build cannot reuse products")
    if args.keys < max(args.workers):
        p.error("each client needs at least one key")
    report = environment(args)
    report["products"] = {arm: (args.built or args.out).resolve()/"bin"/arm for arm in args.arms}
    if args.against:
        report["products"]["before"] = args.against.resolve(strict=True)
    save(args.out / (args.mode+".json"), report)
    with TemporaryDirectory(dir=args.data_dir) as data, TemporaryDirectory(dir=args.out) as tools:
        launcher = RssLauncher(tools, args.cc)
        if not args.built:
            save(args.out/"builds.json", build(args, launcher))
        if args.mode in ("check", "all"):
            probe = Path(tools) / "sync-probe.so"
            subprocess.run([args.cc, "-fPIC", "-shared", HERE/"sync_probe.c", "-o", probe], check=True)
            save(args.out/"correctness.json", check(report["products"], Path(data), probe))
            print("Wire, crash recovery, serialized commits and corruption checks passed.", flush=True)
        if args.mode in ("run", "all"):
            save(args.out/"runtime.json", measure(args, report["products"], Path(data), launcher))
    print(args.out)


if __name__ == "__main__":
    main()
