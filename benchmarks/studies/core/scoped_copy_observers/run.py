"""Measure whole compiler exports or the original named two-cursor copy regions."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.core.compiler_exports.replay import execute
from benchmarks.studies.core.scoped_copy_observers.products import CONFIG, compiler, native_client, operand, saved, standard_library


def unique(rows, identity):
    seen = set()
    result = []
    for row in rows:
        key = identity(row)
        if key not in seen:
            seen.add(key)
            result.append(row)
    return result


def exports(args, old, references, output, workers):
    profile = CONFIG["profiles"][args.profile]
    original = [r for r in old["exports"] if r["panel"] == args.profile]
    selected = original if args.full else unique(
        (r for r in original if r["label"] in profile["quick"]), lambda r: (r["input"], r["role"]))
    tool = original[0]["argv"][0]
    cwd = compiler(args, profile["cwd_role"], tool)[0] if "cwd_role" in profile else None
    env = os.environ | profile.get("environment", {})
    if "stdlib_source" in profile:
        env["VIVE_STDLIB"] = str(standard_library(args, profile["stdlib_source"]))
    elif "stdlib_role" in profile:
        env["VIVE_STDLIB"] = str(compiler(args, profile["stdlib_role"], tool)[0] / "std")
    if profile.get("fixed_input"):
        cwd = output / "compiler-run"
        cwd.mkdir(exist_ok=True)

    def run(row):
        role, label = row["role"], row["label"]
        core, program = compiler(args, role, tool)
        src = operand(args, row["input"])
        argv = [program, *row["argv"][1:]]
        if profile.get("fixed_input"):
            shutil.copyfile(src, cwd / "input.vive")
        else:
            argv[2] = src
        if "--trust-foreign-module" in argv:
            index = argv.index("--trust-foreign-module") + 1
            argv[index] = args.cache / "inputs" / row["input"] / argv[index]
        folder = output / f"{row['stage']}-{label}-{role}-{row['slot']}"
        folder.mkdir(parents=True, exist_ok=True)
        tape = folder / "compiler.callgrind"
        code = folder / ("stdout.rs" if tool == "nativeRust" else "stdout.c")
        status = execute(["valgrind", "--tool=callgrind", "--log-file=" + str(folder / "valgrind.log"),
                          "--callgrind-out-file=" + str(tape), *argv], env, code, folder / "stderr", 0,
                         cwd=cwd or core)
        pid, guest, _ = dump_header(tape, False)
        reference = references["exports"][row["input"]][role]
        return {"label": label, "stage": row["stage"], "role": role, "slot": row["slot"], "pid": pid,
                "argv": list(map(str, argv)), "cwd": str(cwd or core), "standard_library": env.get("VIVE_STDLIB"),
                "whole_compiler_guest_ir": guest, "original_guest_ir": row["ir"], "emitted_bytes": code.stat().st_size,
                "matches_original_output": code.read_bytes() == reference.encode(),
                "profile_process": status, "profile": str(tape.relative_to(output))}
    with ThreadPoolExecutor(max_workers=workers) as pool:
        return list(pool.map(run, selected))


def dump_header(path, marked):
    pid = total = trigger = None
    with path.open() as src:
        for line in src:
            if line.startswith("pid:"):
                pid = int(line.split()[1])
            elif line.startswith("desc: Trigger: Client Request:"):
                trigger = line.split(": ", 3)[-1].strip()
            elif line.startswith("events:") and line.split()[1:] != ["Ir"]:
                raise ValueError(f"unexpected event in {path}")
            elif line.startswith("totals:"):
                total = int(line.split()[1])
    if pid is None or total is None or (marked and trigger is None):
        raise ValueError(f"incomplete Callgrind record in {path}")
    return pid, total, trigger


def copies(args, old, output, workers):
    original = old["copy_clients"]
    selected = original if args.full else unique(original, lambda r: (r["issuer"], r["cc"]))
    def run(row):
        cc, role = row["cc"], row["issuer"]
        exe = native_client(args, role, cc)
        folder = output / (row["panel"] + "-" + row["arm"] + "-" + cc)
        folder.mkdir(parents=True, exist_ok=True)
        with subprocess.Popen([exe], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as check:
            ordinary, error = check.communicate()
            if check.returncode or error:
                raise ValueError((role, cc, check.returncode, error))
        ordinary_process = {"pid": check.pid, "argv": [str(exe)], "stdout": ordinary}
        prefix = folder / "copy.callgrind"
        argv = ["valgrind", "--tool=callgrind", "--instr-atstart=no", "--log-file=" + str(folder / "valgrind.log"),
                "--callgrind-out-file=" + str(prefix), exe]
        with subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as proc:
            stdout, stderr = proc.communicate()
            if proc.returncode or stderr or stdout != ordinary or stdout != "54 complete frame and exit checks passed\n":
                raise ValueError((role, cc, proc.returncode, stdout, stderr))
            pid = proc.pid
        tail_pid, residual, _ = dump_header(prefix, False)
        if tail_pid != pid:
            raise ValueError("residual count came from another process")
        parts = []
        for path in folder.glob("copy.callgrind.*"):
            part_pid, total, trigger = dump_header(path, True)
            scenario, n, calls = re.fullmatch(r"(.+)-(\d+)-(\d+)", trigger).groups()
            if part_pid != pid:
                raise ValueError("copy region came from another process")
            parts.append({"scenario": scenario, "bytes": int(n), "calls": int(calls), "ir": total,
                          "part": int(path.suffix[1:])})
        parts.sort(key=lambda p: (p["scenario"], p["bytes"]))
        observed = {(p["scenario"], p["bytes"], p["calls"]): p["ir"] for p in parts}
        compared = []
        for saved_row in original:
            if (saved_row["issuer"], saved_row["cc"]) != (role, cc):
                continue
            expected = {(p["scenario"], p["bytes"], p["calls"]): p["ir"] for p in saved_row["parts"]}
            if observed.keys() != expected.keys() or len(parts) != len(expected):
                raise ValueError("the marked copy geometry differs from its original 54 regions")
            compared.append({"panel": saved_row["panel"], "arm": saved_row["arm"],
                             "equal_named_ir": sum(observed[k] == v for k, v in expected.items()),
                             "original_residual_ir": saved_row["residual_ir"]})
        return {"panel": row["panel"], "arm": row["arm"], "issuer": role, "cc": cc, "pid": pid,
                "argv": list(map(str, argv)), "stdout": stdout, "ordinary_process": ordinary_process,
                "residual_ir": residual,
                "original_comparisons": compared, "named_regions": parts}
    with ThreadPoolExecutor(max_workers=workers) as pool:
        return list(pool.map(run, selected))


def main():
    profiles = ["copies", *CONFIG["profiles"]]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", choices=profiles)
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/scoped-copy-observers")
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--full", action="store_true", help="execute the full original process and region roster")
    parser.add_argument("--history", action="store_true", help="read the retained compiler or client marks")
    parser.add_argument("--retained-c", action="store_true", help="link the original checked C for the native copy clients")
    parser.add_argument("--compiler", action="append", default=[], metavar="ROLE=CORE")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--clang", default="clang-18")
    parser.add_argument("--gcc", default="gcc-13")
    parser.add_argument("--jobs", type=int, help="parallel compiler/client processes, default four bounded or one full")
    args = parser.parse_args()
    if args.retained_c and args.profile != "copies":
        parser.error("whole-compiler profiles require the original emitter")
    if args.jobs is not None and args.jobs < 1:
        parser.error("--jobs must be positive")
    old = saved("original-observations.json.gz")
    if args.history:
        rows = old["copy_clients"] if args.profile == "copies" else [
            r for r in old["exports"] if r["panel"] == args.profile]
        if args.artifacts:
            args.artifacts.mkdir(parents=True, exist_ok=True)
            (args.artifacts / "original.json").write_text(json.dumps(rows, indent=2) + "\n")
        print(json.dumps({"original_processes": len(rows), "named_copy_regions": sum(len(r.get("parts", [])) for r in rows)}))
        return
    args.cache, args.repo = args.cache.resolve(), args.repo.resolve()
    args.compilers = {name: Path(path).resolve() for name, path in (v.split("=", 1) for v in args.compiler)}
    affinity = sorted(os.sched_getaffinity(0))
    with tempfile.TemporaryDirectory(prefix="vive-scoped-copy-") as temporary:
        output = (args.artifacts or Path(temporary)).resolve()
        output.mkdir(parents=True, exist_ok=True)
        workers = min(args.jobs or (1 if args.full else 4), len(affinity))
        if CONFIG["profiles"].get(args.profile, {}).get("fixed_input"):
            workers = 1
        if args.profile == "copies":
            rows = copies(args, old, output, workers)
        else:
            rows = exports(args, old, saved("original-emissions.json.gz"), output, workers)
        report = {"profile": args.profile, "scope": "full" if args.full else "bounded",
                  "affinity": affinity, "workers": workers, "retained_c": args.retained_c, "rows": rows}
        (output / "result.json").write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps({"profile": args.profile, "source_processes": len(rows),
                          "named_copy_regions": sum(len(r.get("named_regions", [])) for r in rows)}))


if __name__ == "__main__":
    main()
