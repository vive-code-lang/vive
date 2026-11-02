#!/usr/bin/env python3
"""Isolate base32 grouping and digit lookup, then count checked SHA-1 hardware blocks."""
import argparse
import json
from pathlib import Path
import platform
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]


def run(argv, **kwargs):
    return subprocess.run([str(x) for x in argv], check=True, capture_output=True, text=True, **kwargs)


def cid_instructions(build, prepared, work):
    source = prepared / "kernels/db_cid_text"
    product = build["products"]["db_cid_text"]
    flags = ["-O3", "-march=x86-64-v3"]
    driver = work / "cid-driver"
    run(["clang++","-std=c++17",*flags,"-I",prepared/"driver",prepared/"driver/driver.cpp",
         source/"workload.cpp","-ldl","-o",driver])
    control = work / "cid-controls.so"
    run(["clang++","-std=c++17",*flags,"-fPIC","-shared",HERE/"cid_control.cpp","-o",control])
    arms = {name: (control,name) for name in ("digit_arithmetic","digit_table","group_arithmetic","group_table")}
    for arm, binding in product["arms"].items():
        library = work / (arm+".so")
        if arm in ("before","after"):
            run(["clang",*flags,"-fPIC","-shared","-I",prepared/"runtime"/arm,source/(arm+".c"),"-o",library])
        elif arm == "cpp":
            run(["clang++","-std=c++17",*flags,"-fPIC","-shared",source/"baseline.cpp","-o",library])
        else:
            run(["rustc","--crate-type=cdylib","-C","opt-level=3","-C","target-cpu=x86-64-v3",
                 source/"baseline.rs","-o",library])
        arms[arm] = library,binding["symbol"]
    observations = {}
    for arm, (library, symbol) in arms.items():
        profile = work / (arm+".callgrind")
        result = run(["valgrind","--tool=callgrind","--quiet","--collect-atstart=no",
                      "--toggle-collect="+symbol,"--callgrind-out-file="+str(profile),
                      driver,"59-stored-cids",library,symbol,1,1],cwd=source)
        total = next(int(line.split()[1]) for line in profile.read_text().splitlines() if line.startswith("summary:"))
        if not total:
            raise RuntimeError(f"Callgrind recorded no instructions for {symbol}")
        observations[arm] = {"guest_instructions":total, "checksum":int(result.stdout.split()[-1])}
    if len({value["checksum"] for value in observations.values()}) != 1:
        raise RuntimeError("CID controls disagree")
    return observations


def sha1_hardware_blocks(build, prepared, work):
    source = prepared / "kernels/db_docid_v5"
    product = build["products"]["db_docid_v5"]
    observations = {}
    # The original native driver checks all 59 complete state/digest outputs,
    # warms the normal driver once and scans the same rows once under its clock.
    # Each 75-byte namespace/name needs two SHA-1 blocks.
    for arm in (name for name in product["arms"] if name in ("before","after")):
        original = (source/(arm+".c")).read_text()
        fast = "if (a0.len >= 92 && vv_sha1_try(a0.data)) return true;"
        if original.count(fast) != 1:
            raise RuntimeError(f"{arm} does not contain the measured checked SHA-1 dispatch")
        counted = original.replace(fast, "if (a0.len >= 92 && vv_sha1_try(a0.data)) { ++hardware_blocks; return true; }")
        unit = work / (arm+"-sha1.c")
        unit.write_text('#include <stdio.h>\nstatic unsigned hardware_blocks;\n'
                        '__attribute__((destructor)) static void report(void) { fprintf(stderr,"hardware-blocks %u\\n",hardware_blocks); }\n'
                        + counted)
        library = work / (arm+"-sha1.so")
        run(["clang","-O3","-march=native","-fPIC","-shared","-I",prepared/"runtime"/arm,unit,"-o",library])
        binding = product["arms"][arm]
        result = run([product["driver"],"59-stored-names",library,binding["symbol"],1,1],cwd=source)
        observations[arm] = {"hardware_blocks":int(result.stderr.split()[-1]),
                             "checksum":int(result.stdout.split()[-1])}
    return observations


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--built",type=Path,help="reuse a checked native identity build")
    p.add_argument("--before",type=Path,help="also prepare this Core compiler checkout")
    p.add_argument("--after",type=Path,help="use this checkout as the current Core compiler")
    p.add_argument("--out",type=Path,default=Path(tempfile.gettempdir())/"vive-stored-id-controls")
    args = p.parse_args()
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        p.error("the marked guest-instruction and SHA-1 provider observers require x86-64 Linux")
    work = args.out.resolve()
    work.mkdir(parents=True,exist_ok=True)
    built = args.built or work/"checked"
    if args.built is None:
        options = ["--before",args.before] if args.before else []
        if args.after:
            options += ["--after",args.after]
        run([ROOT/"benchmarks/bench","check","--out",built,*options,
             "db-cid-text-stored-journal","db-docid-v5-stored-journal"])
    build = json.loads((built/"build.json").read_text())
    prepared = Path(build["prepared"])
    record = {"compilers":build["manifest"]["compilers"],"toolchains":build["toolchains"],
              "host":json.loads((built/"verification.json").read_text())["host"],
              "stored_rows":59,"scans_per_arm":{"preflight":1,"warmup":1,"measured":1},
              "sha1_blocks_per_row":2,
              "cid_callgrind_target":"x86-64-v3",
              "cid":cid_instructions(build,prepared,work),
              "sha1_native":sha1_hardware_blocks(build,prepared,work)}
    (work/"result.json").write_text(json.dumps(record,indent=2)+"\n")
    print(work/"result.json")


if __name__ == "__main__":
    main()
