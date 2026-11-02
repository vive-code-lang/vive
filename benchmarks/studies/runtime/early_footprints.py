"""Reissue the original observed/default Core programs and two-job foreign client."""
import argparse
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
sys.path.insert(0, str(HERE.parent / "authoring_history"))
from issuers import original_core


OBSERVED = "40563a4c1d23ae3e244fe6737ac13681fa3510e3"
FOREIGN = "22ab1d4e7fcbca6657689faf010846a3a2f2398c"
FILES = {
    "observed": ("core/examples", "core/bench/native/check.py"),
    "foreign": ("core/examples/resource/read-jobs.vive", "core/examples/resource/pending-read.vive",
                "core/bench/foreign/workers.rs", "core/bench/foreign/read-jobs-control.c"),
}
PROGRAM_SIZES = {"chain": {"default": [14608, 2440], "observed": [14640, 2971]},
                 "service": {"default": [14712, 2912], "observed": [18840, 3883]}}
FOREIGN_TEXT = {"clang": {"-O3": [540, 400], "-Os": [554, 401]},
                "gcc": {"-O3": [743, 723], "-Os": [848, 519]}}


def fixture_tree(core, revision, study, out):
    if all((core.parent / name).exists() for name in FILES[study]):
        return core
    directory = out / "original-inputs"
    directory.mkdir(exist_ok=True)
    archive = out / "original-inputs.tar"
    subprocess.run(["git", "-C", REPO, "archive", "--output", archive, revision, *FILES[study]], check=True)
    subprocess.run(["tar", "-xf", archive, "-C", directory], check=True)
    return directory / "core"


def observed_programs(core, inputs, out, clang):
    native = core / ".lake/build/bin/nativeC"
    oracle = runpy.run_path(str(inputs / "bench/native/check.py"))
    cases = oracle["cases"]() + oracle["library_cases"]()
    observations = []
    for name in ("chain", "service"):
        source = inputs / "examples" / (name + ".vive")
        generated = out / (name + ".c")
        generated.write_bytes(subprocess.check_output([native, source], cwd=core))
        selected = [case for case in cases if case.source == source]
        references = [json.loads(subprocess.check_output([native, "reference", source, *case.args], cwd=core))
                      for case in selected]
        for mode in ("default", "observed"):
            exe = out / f"{name}-{mode}"
            flags = ["-DVIVE_OBSERVE=1"] if mode == "observed" else []
            subprocess.run([clang, "-Os", "-std=c11", "-pthread", "-s", *flags, "-I", core / "runtime",
                            generated, core / "runtime/runtime.c", "-o", exe], check=True)
            for case, reference in zip(selected, references):
                result = subprocess.run([exe, *case.args], capture_output=True, timeout=10)
                if mode == "observed":
                    result.check_returncode()
                    oracle["verify"](case, json.loads(result.stdout), reference)
                elif (result.returncode, result.stdout, result.stderr) != (int(case.status == "err"), b"", b""):
                    raise ValueError(f"{name} {case.args} changed the unobserved process outcome")
            sections = subprocess.check_output(["size", "-A", exe], text=True).splitlines()
            text_bytes = next(int(line.split()[1]) for line in sections if line.split()[:1] == [".text"])
            observations.append({"program": name, "mode": mode, "file_bytes": exe.stat().st_size,
                                 "text_bytes": text_bytes, "original_file_text_bytes": PROGRAM_SIZES[name][mode],
                                 "histories": [{"arguments": list(case.args), "outcome": case.status}
                                               for case in selected]})
    return observations


def foreign_symbols(core, inputs, out, clang, gcc, rustc):
    native = core / ".lake/build/bin/nativeC"
    example = inputs / "examples/resource"
    host = inputs / "bench/foreign"
    generated = out / "jobs.c"
    generated.write_bytes(subprocess.check_output([native, "export", example / "read-jobs.vive", "read_jobs",
                                                   "vive_read_jobs", "--trust-foreign-module",
                                                   example / "pending-read.vive"], cwd=core))
    fixture = out / "bytes"
    fixture.write_bytes(bytes([11, 23, 37, 49]))
    observations = []
    for tool, compiler in (("clang", clang), ("gcc", gcc)):
        for option in ("-O3", "-Os"):
            for index, (role, source) in enumerate((("vive", generated), ("c", host / "read-jobs-control.c"))):
                prefix = f"{tool}{option}-{role}"
                obj = out / (prefix + ".o")
                subprocess.run([compiler, "-std=c11", option, "-march=x86-64-v3", "-fPIC",
                                "-ffunction-sections", "-I", core / "runtime", "-c", source, "-o", obj], check=True)
                listing = subprocess.check_output(["nm", "-S", "--size-sort", "--radix=d", obj], text=True)
                symbols = {name: int(size) for line in listing.splitlines() if len(line.split()) == 4
                           for _, size, kind, name in [line.split()] if kind in ("T", "t")}
                exe = out / prefix
                subprocess.run([rustc, "--edition=2021", "-C", "panic=abort", host / "workers.rs",
                                "-C", f"link-arg={obj}", "-o", exe], check=True)
                trace = subprocess.check_output([exe, fixture], text=True, timeout=30)
                histories = [line for line in trace.splitlines() if "result=" in line]
                observations.append({"compiler": tool, "option": option, "role": role, "symbols": symbols,
                                     "defined_text_bytes": sum(symbols.values()),
                                     "original_defined_text_bytes": FOREIGN_TEXT[tool][option][index],
                                     "worker_histories": histories})
    return observations


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("study", choices=FILES)
    parser.add_argument("--core", type=Path, help="prepared original Core tree with nativeC")
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_BENCH_CACHE",
                                                                          tempfile.gettempdir())) / "vive-core-footprints")
    parser.add_argument("--out", type=Path, help="retain generated C, ELF files and observed worker traces")
    parser.add_argument("--clang", default="clang-18")
    parser.add_argument("--gcc", default="gcc-13")
    parser.add_argument("--rustc", default="rustc")
    parser.add_argument("--lake", default="lake")
    args = parser.parse_args()
    revision = OBSERVED if args.study == "observed" else FOREIGN
    core = original_core(args.cache, revision, revision, lake=args.lake, existing=args.core)
    with tempfile.TemporaryDirectory(prefix="vive-core-footprints-") as temporary:
        out = (args.out or Path(temporary)).resolve()
        out.mkdir(parents=True, exist_ok=True)
        inputs = fixture_tree(core, revision, args.study, out)
        if args.study == "observed":
            rows = observed_programs(core, inputs, out, args.clang)
        else:
            rows = foreign_symbols(core, inputs, out, args.clang, args.gcc, args.rustc)
        report = {"source_commit": revision, "study": args.study, "observations": rows}
        compilers = {"clang": args.clang}
        if args.study == "foreign":
            compilers.update(gcc=args.gcc, rust=args.rustc)
        report["toolchains"] = {name: subprocess.check_output([command, "--version"], text=True).splitlines()[0]
                                for name, command in compilers.items()}
        encoded = json.dumps(report, indent=2) + "\n"
        if args.out:
            (out / "qualification.json").write_text(encoded)
        print(encoded, end="")


if __name__ == "__main__":
    main()
