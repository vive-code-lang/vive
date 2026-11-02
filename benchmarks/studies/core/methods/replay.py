"""Replay the original marked method procedures, whole nominal exports and compiler ELF measurements."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
from dataclasses import dataclass
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "footprints"))
from objects import ROOT, issuer_source
from phase import count, prepared
from exports import environment, measure, validate
from timings import direct, physical_cpus, startup

REVISIONS = json.loads((HERE / "issuers.json").read_text())
FAST = {"names": {("repeated", 64)}, "traversal": {("fan", 16)}}


def sdk(role, args, toolchain):
    supplied = getattr(args, role + "_core", None)
    if supplied:
        core = supplied.resolve()
    elif args.sdk_root and role not in ("before", "after"):
        core = args.sdk_root.resolve() / role / "core"
    else:
        core = issuer_source(role, REVISIONS[role], args.cache / "issuers", args.repo)
    env = dict(os.environ, PATH=str(toolchain / "bin") + ":" + os.environ["PATH"], LEAN_SYSROOT=str(toolchain),
               LEAN_PATH=str(core / ".lake/build/lib/lean"), LIBRARY_PATH=str(toolchain / "lib"),
               VIVE_STDLIB=str(core / "std"))
    if role not in ("before", "after"):
        env["LEAN_CC"] = shutil.which("clang-18")
    native = core / ".lake/build/bin/nativeC"
    if not native.is_file():
        subprocess.run([toolchain / "bin/lake", "build", "nativeC"], cwd=core, env=env, check=True)
    return core, native, env


def compiler_size(core, native, family, unified):
    module = "Core" if unified else "Values"
    directory = core / ".lake/build/ir/Vive" / module
    result = {"nativeC": native.stat().st_size}
    if family == "traversal":
        for name in ("Instantiation.c", "Instantiation.c.o.export"):
            result[name] = (directory / name).stat().st_size
    if family == "names":
        unit = directory / "AdmissionInstances.c"
        result["generated_mentions_length"] = "longest" in unit.read_text()
        symbols = subprocess.check_output(["nm", "-S", native], text=True)
        result["length_symbols"] = [line.strip() for line in symbols.splitlines()
                                    if "AdmissionInstances" in line and "longest" in line]
    return result


@dataclass(frozen=True)
class Job:
    cohort: str
    slot: str
    role: str
    region: str
    original: dict


def schedule(args):
    original = json.loads((HERE / args.family / "original.json").read_text())
    groups = list(original.items()) if "historical" in args.cohorts else []
    if args.role:
        groups = [(name, pair) for name, pair in groups if any(row["role"] == args.role for row in pair.values())]
    if args.profile == "bounded":
        groups = groups[-1:]
    if "shipping" in args.cohorts:
        parent, candidate = next(iter(original.values())).values()
        groups.append(("shipping", {"parent": dict(parent, role="before"), "candidate": dict(candidate, role="after")}))
    jobs = []
    for name, pair in groups:
        for slot, source in pair.items():
            for old in source["marked"]:
                shape = old["mode"], old["n"]
                if (args.case == shape or (not args.case and
                        (args.profile == "original" or shape in FAST[args.family]))):
                    jobs.append(Job(name, slot, source["role"], "marked", old))
        for size in (1, 16, 64, 128):
            if args.case and args.case != ("export", size):
                continue
            if not args.case and args.profile == "bounded" and size != 16:
                continue
            # The historical compiler producer reversed the two arms at widths 16 and 128.
            slots = ("candidate", "parent") if size in (16, 128) else ("parent", "candidate")
            for slot in slots:
                source = pair[slot]
                old = next(row for row in source["whole"] if row["records"] == size)
                jobs.append(Job(name, slot, source["role"], "whole", old))
    if args.role:
        jobs = [job for job in jobs if job.role == args.role]
    if not jobs:
        raise ValueError("no selected input and issuer in this study")
    return jobs


def collect(args, directory):
    jobs = schedule(args)
    roles = list(dict.fromkeys(job.role for job in jobs))
    toolchain = args.lean_sysroot or Path(subprocess.check_output(["lean", "--print-prefix"],
                                                                  cwd=args.repo / "core", text=True).strip())
    cpus = physical_cpus()
    workers = min(args.jobs or (1 if args.profile == "original" else 4), len(cpus), len(roles))

    def prepare(role):
        start = time.perf_counter()
        core, native, env = sdk(role, args, toolchain)
        native_env = environment(core)
        role_dir = directory / role
        role_dir.mkdir(parents=True, exist_ok=True)
        unified = role == "after"
        selected = [job for job in jobs if job.role == role]
        timed = {}
        timed["sdk_seconds"] = time.perf_counter() - start
        start = time.perf_counter()
        footprint = compiler_size(core, native, args.family, unified) if not args.case else {"nativeC": native.stat().st_size}
        timed["footprint_seconds"] = time.perf_counter() - start
        meta = dict(revision=REVISIONS[role], footprint=footprint, preparation=timed)
        if not args.case:
            start = time.perf_counter()
            meta["checks"] = validate(core, native_env, role_dir, unified, selected[0].slot)
            timed["resource_checks_seconds"] = time.perf_counter() - start
        has_marks = any(job.region == "marked" for job in selected)
        if has_marks:
            start = time.perf_counter()
            executable = prepared(args.family, role, core, toolchain, env, args.cache, role_dir, unified)
            timed["probe_preparation_seconds"] = time.perf_counter() - start
            if args.family == "traversal" and not args.case:
                from traversal.grid import check_grid
                start = time.perf_counter()
                grid = role_dir / "grid.tsv"
                with grid.open("wb") as output:
                    subprocess.run([executable, "grid", "3"], env=env, stdout=output, check=True)
                meta["graph_grid"] = check_grid(grid)
                timed["grid_seconds"] = time.perf_counter() - start
        if args.breakdown:
            calibrations = {}
            if has_marks:
                calibrations["marked"] = startup(role_dir / "phase", env, None, role_dir, marked=True)
            if any(job.region == "whole" for job in selected):
                calibrations["whole"] = startup(native, native_env, core, role_dir, marked=False)
            meta["no_work_startup"] = calibrations
        return role, (core, env, native_env, role_dir, meta)

    def observe(job):
        core, env, native_env, role_dir, _ = products[job.role]
        output = directory / job.cohort / job.slot
        output.mkdir(parents=True, exist_ok=True)
        old = job.original
        if job.region == "whole":
            row = measure(core, native_env, output, old["records"], job.role == "after", args.breakdown)
        else:
            mode, size = old["mode"], old["n"]
            command = [role_dir / "phase", mode, str(size)]
            timing = {}
            observed, ir = count(command, output, f"{mode}-{size}", env, marked=True, timing=timing)
            if observed.decode().strip() != old["result"]:
                raise ValueError((job.cohort, job.role, mode, size, observed, old["result"]))
            if args.breakdown:
                timing["direct_process_seconds"] = direct(command, env, None, observed)
            row = dict(mode=mode, size=size, ir=ir, result=old["result"], timing=timing)
        return dict(cohort=job.cohort, slot=job.slot, role=job.role, region=job.region,
                    original_ir=old["ir"] if job.cohort != "shipping" else None, **row)

    with ExitStack() as stack:
        run = map
        if workers > 1:
            available = iter(cpus[:workers])
            pool = stack.enter_context(ThreadPoolExecutor(workers,
                initializer=lambda: os.sched_setaffinity(0, {next(available)})))
            run = pool.map
        start = time.perf_counter()
        products = dict(run(prepare, roles))
        prepare_seconds = time.perf_counter() - start
        start = time.perf_counter()
        rows = list(run(observe, jobs))
        observe_seconds = time.perf_counter() - start
    result = dict(study=args.family, profile=args.profile, roles={role: products[role][-1] for role in roles},
                  observations=rows, jobs=workers, preparation_wall_seconds=prepare_seconds,
                  observation_wall_seconds=observe_seconds)
    if args.image_map:
        from images import compare
        result["compiler_images"] = compare({role: sdk(role, args, toolchain)[0] for role in ("before", "after")})
    return result


def case_key(value):
    name, size = value.split(":")
    return name, int(size)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("family", choices=("names", "disposal", "traversal"))
    p.add_argument("--profile", choices=("bounded", "original"), default="bounded")
    p.add_argument("--jobs", type=int, help="independent workers; bounded uses up to four physical cores, original uses one")
    p.add_argument("--role", choices=tuple(REVISIONS), help="measure one real issuer")
    p.add_argument("--case", type=case_key, help="one recorded operation and size, such as repeated:64, fan:16 or export:16")
    p.add_argument("--breakdown", action="store_true", help="also time the direct selected programs and no-work Callgrind starts")
    p.add_argument("--cohorts", choices=("historical", "shipping"), nargs="+", default=["historical", "shipping"])
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/core-methods")
    p.add_argument("--sdk-root", type=Path, help="historical SDKs as ROLE/core subdirectories")
    p.add_argument("--before-core", type=Path)
    p.add_argument("--after-core", type=Path)
    p.add_argument("--lean-sysroot", type=Path, help="matching Lean 4.19.0 toolchain")
    p.add_argument("--products", type=Path, help="retain the actual compiler outputs, linked probes and profiles")
    p.add_argument("--image-map", action="store_true", help="measure stripped shipping compilers and their linked text extents")
    p.add_argument("--out", "--output", type=Path)
    args = p.parse_args()
    start = time.monotonic()
    if args.products:
        args.products.mkdir(parents=True, exist_ok=True)
        result = collect(args, args.products.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="vive-methods-") as temporary:
            result = collect(args, Path(temporary))
    result["study_seconds"] = time.monotonic() - start
    text = json.dumps(result, separators=(",", ":")) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text)
    else:
        print(text, end="")
