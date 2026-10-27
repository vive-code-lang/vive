"""Time the ordinary scalar ABI and a registered FFmpeg resampling callback."""
import argparse
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "ffmpeg", "fir", "work"):
        cli.add_argument("--" + name, type=Path, required=True)
    ns = cli.parse_args()
    core, ff, fir, work = (p.resolve() for p in (ns.core, ns.ffmpeg, ns.fir, ns.work))
    work.mkdir(parents=True, exist_ok=True)
    generated = work / "generated"
    generated.mkdir(exist_ok=True)
    journal = {"machine": platform.machine(), "affinity": sorted(os.sched_getaffinity(0)), "commands": []}

    def run(label, args):
        args = list(map(str, args))
        start = time.time_ns()
        with (work / (label + ".stdout")).open("wb") as out, (work / (label + ".stderr")).open("wb") as err:
            result = subprocess.run(args, cwd=work, stdout=out, stderr=err)
        journal["commands"].append({"label": label, "argv": args, "start_ns": start,
                                    "end_ns": time.time_ns(), "status": result.returncode})
        (work / "commands.json").write_text(json.dumps(journal, indent=2) + "\n")
        if result.returncode:
            raise RuntimeError((label, (work / (label + ".stderr")).read_text()[-1200:]))
        return work / (label + ".stdout")

    for cc in ("clang", "gcc", "clang++", "rustc"):
        run(cc + "-version", [cc, "--version"])
    run("host", ["lscpu"])
    shutil.copyfile(ff / "ffbuild/config.mak", work / "ffmpeg-config.mak")
    native = core / ".lake/build/bin/nativeC"
    fir_c = generated / "fir.c"
    shutil.copyfile(run("emit-fir", [native, "export", fir, "swr_fir_float", "vive_swr_fir_float"]), fir_c)
    num = core / "design/ieee/consumers/number.vive"
    run("emit-number", [native, "export-many", num, generated,
                        "number_float", "vive_number_float", "number_positive", "vive_number_positive",
                        "number_negative", "vive_number_negative"])
    strict = ["-O3", "-march=native", "-frounding-math", "-ffp-contract=off", "-fno-fast-math"]
    includes = ["-I", core / "runtime"]
    for cc in ("clang", "gcc"):
        exe = work / ("fir-" + cc)
        run(cc + "-fir-build", [cc, "-std=gnu11", *strict, "-no-pie", *includes, "-I", ff, "-I", ff / "src",
                                HERE / "fir.c", fir_c, ff / "libswresample/libswresample.a",
                                ff / "libavutil/libavutil.a", "-lm", "-pthread", "-ldl", "-o", exe])
        run(cc + "-fir-symbols", ["nm", "-n", "-S", exe])
        run(cc + "-fir-elf", ["size", exe])
        run(cc + "-fir", [exe])
    rust = work / "rust.o"
    cpp = work / "cpp.o"
    run("rust-build", ["rustc", HERE / "number.rs", "--edition=2021", "--crate-type=lib",
                       "--emit=obj", "-Copt-level=3", "-Ctarget-cpu=native", "-Cpanic=abort", "-o", rust])
    run("cpp-build", ["clang++", "-std=c++20", *strict, *includes, "-c", HERE / "number.cc", "-o", cpp])
    exe = work / "number"
    run("number-build", ["clang", "-std=c11", *strict, *includes, "-no-pie", HERE / "number.c",
                         *sorted(generated.glob("vive_number*.c")), rust, cpp, "-lm", "-o", exe])
    run("number-symbols", ["nm", "-n", "-S", exe])
    run("number-assembly", ["objdump", "-d", exe])
    run("number-elf", ["size", exe])
    run("number", [exe])


if __name__ == "__main__":
    main()
