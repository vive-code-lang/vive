# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Build, run and measure standalone receiver handoffs on Linux."""
import argparse
import csv
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[3]
ARMS = {"vive": "vive_delegate", "hand": "hand_delegate",
        "rust": "rust_delegate", "cpp": "cpp_delegate"}


def run(args, **kwargs):
    return subprocess.run(args, check=True, **kwargs)


def build_profile(out, profile, generated, cc, cxx, rust, *, runtime=None):
    runtime = runtime or CORE / "runtime"
    sub = out / profile
    sub.mkdir(exist_ok=True)
    level = "-O3" if profile == "speed" else "-Os"
    flags = [level, "-ffunction-sections", "-fdata-sections", "-pthread"]
    sources = {"vive": generated, "hand": HERE / "provider_control.c",
               "provider": runtime / "owned_channel.c", "cpp": HERE / "control.cpp"}
    for name, source in sources.items():
        compiler, standard = (cxx, "-std=c++20") if name == "cpp" else (cc, "-std=c11")
        run([compiler, *flags, standard, "-I", runtime, "-c", source, "-o", sub / (name + ".o")])
    run([rust, "--edition=2021", "--crate-type=staticlib", "-C", "opt-level=" + ("3" if profile == "speed" else "s"),
         "-C", "panic=abort", "control.rs", "-o", sub / "librust.a"], cwd=HERE)
    rows = []
    for arm, symbol in ARMS.items():
        driver = sub / (arm + "-main.o")
        run([cc, *flags, "-std=c11", "-DENTRY=" + symbol, "-c", HERE / "standalone.c", "-o", driver])
        objects = [driver, sub / ("librust.a" if arm == "rust" else arm + ".o")]
        if arm in ("vive", "hand"):
            objects.append(sub / "provider.o")
        for linkage in ("system", "static"):
            exe = sub / f"{arm}-{linkage}"
            linker = cxx if arm == "cpp" else cc
            command = [linker, *flags, "-Wl,--as-needed,--gc-sections", "-s"]
            if linkage == "static":
                command.append("-static")
            run([*command, *objects, "-ldl", "-lm", "-o", exe])
            for seed in (0, 17, 2**64-1):
                word = subprocess.check_output([exe, str(seed)], text=True, timeout=10).strip()
                if word != str(seed):
                    raise ValueError(f"{exe}: seed={seed}, output={word}")
            dynamic = subprocess.check_output(["readelf", "-dW", exe], text=True)
            dependencies = re.findall(r'\(NEEDED\).*?\[(.*?)\]', dynamic)
            if linkage == "static" and dependencies:
                raise ValueError(f"static image has dependencies: {dependencies}")
            sections = subprocess.check_output(["size", "-A", exe], text=True)
            text = next(int(parts[1]) for line in sections.splitlines()
                        if (parts := line.split()) and parts[0] == ".text")
            rows.append([profile, linkage, arm, exe.stat().st_size, text, ",".join(dependencies) or "-"])
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    generated = out / "delegate.c"
    with generated.open("w") as source:
        run([CORE / ".lake/build/bin/nativeC", "export", HERE.parent / "delegate_receiver.vive",
             "net", "vive_delegate", "--trust-foreign-module", CORE / "std/owned_channel.vive"], stdout=source)
    with (out / "sizes.tsv").open("w") as result:
        writer = csv.writer(result, delimiter="\t", lineterminator="\n")
        writer.writerow(["profile", "link", "arm", "file_bytes", "text_bytes", "DT_NEEDED"])
        for profile in ("speed", "size"):
            writer.writerows(build_profile(out, profile, generated, os.getenv("CC", "clang-18"),
                                           os.getenv("CXX", "clang++-18"), os.getenv("RUSTC", "rustc")))


if __name__ == "__main__":
    main()
