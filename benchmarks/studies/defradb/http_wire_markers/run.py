#!/usr/bin/env python3
"""Profile the three original checked parser roots on 48 complete DefraDB wires."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.defradb.http_wire_markers.client import write_client
from benchmarks.studies.defradb import marker_issuers
from benchmarks.toolchain_sources import archive, build_issuer

APP = "0af3ab9a4fcfe2415b3fb80b4c4e6b2bb718f9f8"
REQUEST = "ports/defradb/natural_http/request.vive"
FILES = [REQUEST, "ports/defradb/natural_schema/sdl.vive",
         "core/std/ascii.vive", "core/std/byte_order.vive", "core/std/byte_search.vive"]
GROUPS = ("natural_http_request", "natural_http_stock_request", "natural_http_dynamic_request")
HISTORICAL = {"manual": "9de1a725", "easy-held": "9de1a725", "easy-search": "d1b62b18"}
FROZEN = {"before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
          "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}
WITNESS = "48 actual requests x 3 complete parsers"


def unpack(packet, target):
    target.mkdir(parents=True, exist_ok=True)
    with tarfile.open(packet) as tar:
        tar.extractall(target, filter="data")


def grade(directory, roles, orders):
    rows = []
    for order in orders:
        for role in roles:
            process = []
            for index, group in enumerate(GROUPS, 1):
                trace = (directory / f"{role}.{order}.cg.{index}").read_text()
                def field(name):
                    return re.search(rf"^{name}: (.+)$", trace, re.M)[1]
                if field("events") != "Ir" or f"desc: Trigger: Client Request: {group}\n" not in trace:
                    raise RuntimeError(f"missing {group} marker in {role}/{order}")
                process.append(dict(role=role, order=order, root=group, pid=int(field("pid")),
                                    instructions=int(field("totals"))))
            if len({row["pid"] for row in process}) != 1:
                raise RuntimeError(f"mixed processes in {role}/{order}")
            rows.extend(process)
    return rows


def core(args, pin):
    if pin in args.cores:
        root = args.cores[pin]
        return root / ".lake/build/bin/nativeC", root / "runtime"
    if pin in FROZEN:
        root = build_issuer(args.repo, args.cache / "compilers", FROZEN[pin], args.lake)
        return root / ".lake/build/bin/nativeC", root / "runtime"
    if args.profile == "reissue":
        return marker_issuers.compiler(args.repo, args.cache / "compilers", pin, args.lake)
    root = marker_issuers.source(args.repo, args.cache / "compilers", pin)
    return root / ".lake/build/bin/nativeC", root / "runtime"


def emit(args, role, inputs, build, native):
    tree = build / (role + "-source")
    tree.mkdir(parents=True, exist_ok=True)
    archive(args.repo, APP, FILES, tree)
    if role != "manual":
        shutil.copyfile(HERE / "ordinary-search.vive", tree / "core/std/byte_search.vive")
    if role == "after":
        for file in tree.rglob("*.vive"):
            file.write_bytes(file.read_bytes().replace(b"import storage\n", b""))
    emitted = []
    for name in GROUPS:
        unit = build / (role + "-" + name + ".c")
        code = subprocess.check_output([native, "export", tree / REQUEST, name, "vive_" + name])
        if role in HISTORICAL and code != (inputs / unit.name).read_bytes():
            raise RuntimeError(f"source reissue differs for {role}/{name}")
        unit.write_bytes(code)
        emitted.append(unit)
    return emitted


def actor(args, role, inputs, build):
    binary = build / (role + ".elf")
    if binary.is_file() and args.profile != "reissue":
        return binary
    if role in ("cpp", "rust"):
        driver = build / "driver.o"
        subprocess.run([args.cc, "-std=c11", "-O3", "-c", build / "replay.c", "-o", driver], check=True)
        if role == "cpp":
            obj = build / "cpp.o"
            subprocess.run([args.cxx, "-std=c++20", "-O3", "-c", HERE / "captured.cpp", "-o", obj], check=True)
            subprocess.run([args.cxx, obj, driver, "-o", binary], check=True)
        else:
            lib = build / "captured.a"
            subprocess.run([args.rustc, "--edition=2021", "--crate-type=staticlib", "-Copt-level=3",
                            "-Cpanic=abort", HERE / "captured.rs", "-o", lib], check=True)
            subprocess.run([args.cc, driver, lib, "-lpthread", "-ldl", "-lm", "-o", binary], check=True)
    else:
        native, runtime = core(args, HISTORICAL.get(role, role))
        units = [inputs / (role + "-" + name + ".c") for name in GROUPS]
        if role in FROZEN or args.profile == "reissue":
            units = emit(args, role, inputs, build, native)
        subprocess.run([args.cc, "-std=c11", "-O3", "-I", runtime, *units, build / "replay.c",
                        "-o", binary], check=True)
    return binary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", choices=("quick", "original", "reissue", "controls", "recorded"), default="quick")
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks")
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--core", action="append", default=[], metavar="PIN=CORE")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--cc", default="clang-18")
    parser.add_argument("--cxx", default="clang++-18")
    parser.add_argument("--rustc", default="rustc")
    parser.add_argument("--cpu", type=int)
    args = parser.parse_args()
    args.cores = {key: Path(value).resolve() for key, value in (v.split("=", 1) for v in args.core)}
    args.cache = args.cache.resolve()
    out = (args.artifacts or Path(tempfile.mkdtemp(prefix="vive-http-wires-"))).resolve()
    out.mkdir(parents=True, exist_ok=True)
    roles = tuple(HISTORICAL) if args.profile != "controls" else ("before", "after", "cpp", "rust")
    orders = (0, 1) if args.profile in ("original", "reissue", "recorded") else (0,)
    processes = []
    if args.profile == "recorded":
        unpack(HERE / "original-marks.tar.gz", out)
    else:
        if args.cpu is not None:
            os.sched_setaffinity(0, {args.cpu})
        build = args.cache / "http-captured-parser" / ("source-built" if args.profile == "reissue" else "linked")
        inputs = args.cache / "http-captured-parser" / "inputs"
        unpack(HERE / "inputs.tar.gz", inputs)
        build.mkdir(parents=True, exist_ok=True)
        write_client(inputs / "capture", build)
        programs = {role: actor(args, role, inputs, build) for role in roles}
        for order in orders:
            for role in roles if order == 0 else reversed(roles):
                argv = ["valgrind", "--tool=callgrind", "--instr-atstart=no",
                        "--callgrind-out-file=" + str(out / f"{role}.{order}.cg"), str(programs[role])]
                proc = subprocess.Popen(argv, env=os.environ | {"ORDER": str(order)},
                                        stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
                stdout, stderr = proc.communicate()
                if proc.returncode or stdout.strip() != WITNESS:
                    raise RuntimeError((role, order, proc.returncode, stdout, stderr))
                processes.append(dict(role=role, order=order, pid=proc.pid, argv=argv,
                                      status=proc.returncode, stdout=stdout.strip()))
    rows = grade(out, roles, orders)
    result = dict(profile=args.profile, input_requests=48, input_bytes=9008,
                  physical_processes=len({row["pid"] for row in rows}), marks=rows, processes=processes)
    (out / "report.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
