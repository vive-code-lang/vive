#!/usr/bin/env python3
"""Observe one prepared UTF text operation in each stock native arm on Linux."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from fnmatch import fnmatchcase
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
REPRESENTATIVE = (
    "std-text-ascii-case-lower-uppercase-65536",
    "std-text-ascii-case-copy-lower-mixed-65536",
    "std-text-ascii-query-classify-early-unicode-65536",
    "std-text-ascii-query-compare-late-mismatch-65536",
    "std-text-utf8-indexed-insert-middle-spare-330",
    "std-text-utf8-indexed-remove-tail-tight-40960",
    "std-text-utf8-range-insert-front-spare-4100",
    "std-text-utf8-range-grow-past-tail-tight-4100",
    "std-text-utf8-range-equal-middle-tight-65540",
    "std-text-utf16-conversion-strict-bmp-65536",
    "std-text-utf16-conversion-lossy-unpaired-tail-65536",
    "std-text-utf16-conversion-encode-surrogates-65536",
)


def execute(argv, **kwargs):
    return subprocess.run([str(x) for x in argv], check=True, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, **kwargs)


def callgrind_build(prepared, output, selected):
    """Use the x86-64-v3 target from the original counters; Valgrind cannot execute AVX-512."""
    wrappers = output / "compilers"
    wrappers.mkdir(parents=True, exist_ok=True)
    options = []
    for option, name, key in (("--cc","clang","CC"),("--cxx","clang++","CXX"),("--rustc","rustc","RUSTC")):
        actual = shutil.which(os.environ.get(key,name))
        wrapper = wrappers / name
        wrapper.write_text("#!/usr/bin/env python3\nimport os,sys\n"
                           "flags={'-march=native':'-march=x86-64-v3','-Ctarget-cpu=native':'-Ctarget-cpu=x86-64-v3'}\n"
                           + f"program={actual!r}\nos.execv(program,[program,*[flags.get(a,a) for a in sys.argv[1:]]])\n")
        wrapper.chmod(0o755)
        options.extend((option,wrapper))
    execute([ROOT/"benchmarks/bench","check","--prepared",prepared,"--out",output,
             "--jobs","4",*options,*selected])
    return json.loads((output/"build.json").read_text())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", nargs="*", help="one or more registered case patterns")
    parser.add_argument("--built", type=Path, help="directory containing stock build.json")
    parser.add_argument("--instruction-build",type=Path,help="reuse an x86-64-v3 stock build for Valgrind")
    parser.add_argument("--prepare-instructions",type=Path,help="retain the x86-64-v3 diagnostic build here")
    parser.add_argument("--out", type=Path, default=Path(tempfile.gettempdir())/"vive-text-counter-results.json")
    parser.add_argument("--before", type=Path, help="also build the requested earlier compiler")
    parser.add_argument("--jobs", type=int, default=4, help="independent counter processes")
    parser.add_argument("--all", action="store_true", help="collect all historical and small input shapes")
    parser.add_argument("--metric", choices=("allocation","instructions","both"), default="both")
    args = parser.parse_args()
    if platform.system() != "Linux":
        parser.error("live guest instructions and allocator interposition use Linux/glibc with Valgrind")
    chosen = args.cases or (("std-text-*",) if args.all else REPRESENTATIVE)
    with tempfile.TemporaryDirectory(prefix="vive-text-counters-") as tmp:
        work = Path(tmp)
        built = args.built or work / "build"
        if not args.built:
            options = ["--before", args.before] if args.before else []
            execute([ROOT/"benchmarks/bench","check","--out",built,*options,*chosen])
        build = json.loads((built/"build.json").read_text())
        cases = [c for c in build["cases"] if any(fnmatchcase(c["name"],p) for p in chosen)]
        if not cases:
            parser.error("no requested text shapes in this native build")
        measures = ("allocation","instructions") if args.metric == "both" else (args.metric,)
        instruction_products = build["products"]
        if "instructions" in measures and platform.machine() == "x86_64":
            if args.instruction_build:
                instruction_build = json.loads((args.instruction_build/"build.json").read_text())
            else:
                instruction_build = callgrind_build(build["prepared"],args.prepare_instructions or work/"v3",chosen)
            instruction_products = instruction_build["products"]
        for metric in measures:
            flags = ["-DVIVE_TEXT_INSTRUCTIONS"] if metric == "instructions" else []
            execute([os.environ.get("CC","cc"),"-std=c11","-O2","-fPIC","-shared",*flags,
                     HERE/"observe.c","-o",work/(metric+".so")])
        result = {"host": platform.machine(), "toolchains": build["toolchains"],
                  "compilers": build["manifest"]["compilers"], "cases": {}}
        if "instructions" in measures:
            result["instruction_target"] = "x86-64-v3" if platform.machine()=="x86_64" else "native"
        def observe(case):
            product = build["products"][case["kernel"]]
            row = {}
            for arm in product["arms"]:
                observation = {}
                for metric in measures:
                    executable = product if metric=="allocation" else instruction_products[case["kernel"]]
                    native = executable["arms"][arm]
                    command = [executable["driver"],case["shape"],native["library"],native["symbol"],1,0]
                    env = {**os.environ, "LD_PRELOAD": str(work/(metric+".so"))}
                    if metric == "allocation":
                        run = execute(command,cwd=executable["inputs"],env=env)
                        counts = re.search(r"^VIVE_TEXT_ALLOCATION (\d+) (\d+) (\d+) (\d+)$",run.stderr,re.M)
                        observation.update(zip(("allocations","resizes","releases","requested_bytes"),
                                               map(int,counts.groups())))
                    else:
                        profile = work/(case["name"]+"-"+arm+".callgrind")
                        execute(["valgrind","--tool=callgrind","--quiet","--instr-atstart=no",
                                 "--callgrind-out-file="+str(profile),*command],cwd=executable["inputs"],env=env)
                        match = re.search(r"^totals:\s+(\d+)",profile.read_text(),re.M)
                        observation["guest_instructions"] = int(match[1])
                row[arm] = observation
            return case["name"], row

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for name, row in pool.map(observe,cases):
                result["cases"][name] = row
                print(name,flush=True)
        args.out.parent.mkdir(parents=True,exist_ok=True)
        args.out.write_text(json.dumps(result,indent=2)+"\n")


if __name__ == "__main__":
    main()
