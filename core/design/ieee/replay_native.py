"""Replay the frozen reference inputs on a native x86-64 or AArch64 process."""
import argparse
import json
from pathlib import Path
import platform
import subprocess

from check import HERE, equivalent

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--corpus", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    exe = work/"native"
    build = [args.cc,"-std=c11","-O2","-frounding-math","-ffp-contract=off","-fno-fast-math",
             HERE/"driver.c","-lm","-o",exe]
    subprocess.run(build,check=True)
    data = (args.corpus/"inputs.txt").read_bytes()
    expected = list(map(int,(args.corpus/"soft.stdout").read_text().splitlines()))
    process = subprocess.run([exe],input=data,capture_output=True,check=True)
    (work/"native.stdout").write_bytes(process.stdout)
    (work/"native.stderr").write_bytes(process.stderr)
    actual = list(map(int,process.stdout.splitlines()))
    different = 0
    for line, gold, got in zip(data.splitlines(),expected,actual,strict=True):
        w, op, *operands = line.decode().split()
        row = (int(w),op,*map(int,operands))
        assert equivalent(row,gold,got), (row,hex(gold),hex(got))
        different += gold != got
    controls = {}
    for name in ("upward","flush"):
        child = subprocess.run([exe,name],capture_output=True)
        assert child.returncode == 2 and not child.stdout
        controls[name] = child.stderr.decode().strip()
    report = {"host":platform.platform(),"cpu":platform.machine(),"rows":len(actual),
              "compile":list(map(str,build)),"compiler":subprocess.check_output([args.cc,"--version"],text=True).splitlines()[0],
              "environment":process.stderr.decode().strip(),"refused":controls,"quiet_nan_differences":different}
    (work/"results.json").write_text(json.dumps(report,indent=2)+"\n")
    print(f"{len(actual)} native outcomes admitted")
