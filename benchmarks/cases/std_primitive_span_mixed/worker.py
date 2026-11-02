#!/usr/bin/env python3
"""Replay the scoped span allocation and isolated lookup worker study."""
import argparse
import contextlib
import importlib.util
import io
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parents[3]
HISTORICAL=ROOT/"core/bench/read-span"


def run(*argv):
    return subprocess.check_output(argv,text=True)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--core",type=Path,default=os.environ.get("VIVE_CORE"),help="built Core checkout with vive and nativeC")
    p.add_argument("--check-only",action="store_true")
    p.add_argument("--artifacts",type=Path)
    args=p.parse_args()
    core=args.core or ROOT/"core"
    if not (core/".lake/build/bin/nativeC").is_file():
        common=Path(run("git","-C",ROOT,"rev-parse","--path-format=absolute","--git-common-dir").strip()).parent
        core=common/"core"
    core=core.resolve()
    spec=importlib.util.spec_from_file_location("historical_read_span",HISTORICAL/"check.py")
    original=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(original)
    original.CORE=core
    original.BIN=core/".lake/build/bin"
    with tempfile.TemporaryDirectory(prefix="vive-read-span-worker-") as temp:
        out=args.artifacts.resolve() if args.artifacts else Path(temp)
        out.mkdir(parents=True,exist_ok=True)
        summary=io.StringIO()
        with contextlib.redirect_stdout(summary):original.check_calls(out)
        (out/"generated.c").write_bytes((out/"query.c").read_bytes())
        flags=["-O3","-fPIC","-ffunction-sections"]
        linux=platform.system()=="Linux"
        x86=linux and platform.machine()=="x86_64"
        if x86:flags.append("-march=x86-64-v3")
        codegen=HISTORICAL/"codegen"
        cc=os.environ.get("CC","clang")
        cxx=os.environ.get("CXX","clang++")
        run(cc,"-std=c11",*flags,"-I",core/"runtime","-I",out,"-c",codegen/"lookup.c","-o",out/"vive.o")
        run(cxx,"-std=c++20",*flags,"-c",codegen/"lookup.cpp","-o",out/"cpp.o")
        rust=["-Copt-level=3","-Cpanic=abort","-Crelocation-model=pic"]
        if x86:rust.append("-Ctarget-cpu=x86-64-v3")
        run(os.environ.get("RUSTC","rustc"),"--crate-type=lib","--emit=obj",*rust,codegen/"lookup.rs","-o",out/"rust.o")
        measurements=[]
        if linux:
            for arm in ("vive","cpp","rust"):
                obj=out/(arm+".o")
                symbol=next(line for line in run("nm","-S",obj).splitlines() if line.endswith(" T lookup"))
                asm=run("objdump","-d","--disassemble=lookup",obj)
                instructions=sum(bool(re.match(r"^\s*[0-9a-f]+:\s+([0-9a-f]{2}\s+)+",line)) for line in asm.splitlines())
                measurements.append({"arm":arm,"entry_symbol_bytes":int(symbol.split()[1],16),"native_instructions":instructions})
        report={"source":"fresh original nested-span query, exact observed allocator and isolated lookup workers",
                "checks":summary.getvalue().strip(),"allocation_attempts_per_call":1,"releases_on_allocation_success":1,
                "releases_on_refused_allocation":0,"linux_elf_workers":measurements,
                "scope":"The original host checks exact allocation and release on every native call and compares its result with the independent reference machine. The isolated lookup object excludes caller allocation, admission and nesting. GNU ELF symbol/instruction sizes are reported on Linux."}
        if args.artifacts:(out/"report.json").write_text(json.dumps(report,indent=2)+"\n")
        print(json.dumps(report,indent=2))
if __name__=="__main__":main()
