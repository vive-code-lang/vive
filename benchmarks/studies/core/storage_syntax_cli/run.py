"""Profile the original sixteen-root local C export and no-argument compiler usage."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
import os
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.core.compiler_exports.replay import execute, observe_ir
from benchmarks.studies.core.scoped_copy_observers.products import compiler, operand
from benchmarks.studies.core.scoped_copy_observers.run import dump_header

PARSE_CALLER = "l___private_Vive_Values_KeyProcedures_0__Vive_Values_Keys_library___elambda__1"
PARSE_CALLEE = "l_Vive_Values_parseProgram"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/scoped-copy-observers")
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--compiler", action="append", default=[], metavar="ROLE=CORE")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--history", action="store_true")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    original = json.loads(gzip.decompress((HERE / "original.json.gz").read_bytes()))
    if args.history:
        if args.artifacts:
            args.artifacts.mkdir(parents=True, exist_ok=True)
            (args.artifacts / "original.json").write_text(json.dumps(original, indent=2) + "\n")
        print(json.dumps({"original_local_exports": 2, "original_usage_refusals": 2}))
        return
    args.cache, args.repo = args.cache.resolve(), args.repo.resolve()
    args.compilers = {role: Path(p).resolve() for role, p in (a.split("=", 1) for a in args.compiler)}
    affinity = sorted(os.sched_getaffinity(0))
    with tempfile.TemporaryDirectory(prefix="vive-storage-syntax-cli-") as temp:
        output = (args.artifacts or Path(temp)).resolve()
        output.mkdir(parents=True, exist_ok=True)

        def run(row):
            core, program = compiler(args, row["role"])
            argv = [program, *row["argv"][1:]]
            if row["case"] == "multi16":
                argv[2] = operand(args, "storage-syntax/single-key")
            folder = output / (row["case"] + "-" + row["role"])
            folder.mkdir(parents=True, exist_ok=True)
            profile, stdout, stderr = folder / "compiler.callgrind", folder / "stdout", folder / "stderr"
            usage = execute(["valgrind", "--tool=callgrind", "--log-file=" + str(folder / "valgrind.log"),
                             "--callgrind-out-file=" + str(profile), *argv], os.environ, stdout, stderr,
                            row["status"], cwd=core)
            pid, guest, _ = dump_header(profile, False)
            template = observe_ir(profile, predicates={"template_parse": lambda a, b: a == PARSE_CALLER and b == PARSE_CALLEE})["template_parse"]
            if stdout.read_bytes() != row["stdout"].encode() or stderr.read_bytes() != row["stderr"].encode():
                raise ValueError(f"{row['role']} {row['case']} changed the original CLI output")
            return {"case": row["case"], "role": row["role"], "argv": list(map(str, argv)), "pid": pid,
                    "status": row["status"], "guest_ir": guest, "original_guest_ir": row["guest_ir"],
                    "stdout_bytes": stdout.stat().st_size, "stderr_bytes": stderr.stat().st_size,
                    "matches_original_output": True, "template_parse": template,
                    "original_template_parse_calls": row["template_parse"], "profile_process": usage}

        workers = min(args.jobs, len(affinity))
        with ThreadPoolExecutor(max_workers=workers) as pool:
            rows = list(pool.map(run, original["rows"]))
        (output / "result.json").write_text(json.dumps({"affinity": affinity, "workers": workers, "rows": rows}, indent=2) + "\n")
        print(json.dumps({"local_exports": sum(r["case"] == "multi16" for r in rows),
                          "usage_refusals": sum(r["status"] == 2 for r in rows),
                          "template_parse_calls": sum(r["template_parse"]["calls"] for r in rows)}))


if __name__ == "__main__":
    main()
