"""Reissue the two original vector algorithms and link their Rust lifecycle control."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.ffmpeg.format_footprints.prepare import extract

ISSUER = "941042fba85e33f7236c38ab817157e5b30e6892"
COMPILER_FILES = ("core/Vive", "core/Vive.lean", "core/NativeMain.lean", "core/lake-manifest.json",
                  "core/lakefile.toml", "core/lean-toolchain", "core/std/structural_keys.vive", "core/runtime")
SOURCE_FILES = (*COMPILER_FILES, "core/std/compaction.vive", "core/std/owned_vector.vive",
                "core/bench/vector-shifts", "core/bench/owned-vector/driver.c")
KINDS = ("ordered_edits", "swap_edits")


def build_controls(source, output, native, cc, rustc, kinds=KINDS):
    core = source / "core"
    shared = core / "bench/vector-shifts"
    direct = source / "positioned-cursor/direct"
    direct.mkdir(parents=True, exist_ok=True)
    direct_std = source / "proof-only-main/core/std"
    direct_std.mkdir(parents=True, exist_ok=True)
    for name in ("compaction.vive", "owned_vector.vive"):
        shutil.copyfile(core / "std" / name, direct_std / name)
    shutil.copyfile(HERE/"remove.vive", direct/"remove.vive")
    with (direct/"workload.vive").open("wb") as f:
        subprocess.run(["patch", "-s", "-F", "0", "-o", "-", shared/"workload.vive", HERE/"workload.patch"],
                       stdout=f, check=True)
    output.mkdir(parents=True, exist_ok=True)
    archive = output / "librust.a"
    rust = [rustc, "--crate-type=staticlib", "--edition=2021", "-Copt-level=2", "-Cpanic=abort",
            str(shared/"controls.rs"), "-o", str(archive)]
    subprocess.run(rust, check=True)
    driver = core / "bench/owned-vector/driver.c"
    flags = [cc, "-O2", "-std=c11", "-DVIVE_OBSERVE=0"]
    products, commands = {}, []
    for kind in kinds:
        folder = output / kind
        folder.mkdir(exist_ok=True)
        shutil.copyfile(shared/(kind+".vive"), direct/(kind+".vive"))
        arms = products[kind] = {}
        for role, root in (("parent",shared),("direct",direct)):
            c = folder / (role+".c")
            export = [str(native), "export", str(root/(kind+".vive")), kind+"_run", "vive_"+kind]
            with c.open("wb") as f:
                subprocess.run(export, stdout=f, check=True)
            exe = folder / role
            link = [*flags, "-I", str(core/"runtime"), "-DKERNEL=vive_"+kind, str(driver), str(c), "-o", str(exe)]
            subprocess.run(link, check=True)
            arms[role] = str(exe)
            commands.append(dict(kind=kind, role=role, export=export, link=link))
        exe = folder / "rust"
        link = [*flags, "-DKERNEL=run_"+kind, str(driver), str(archive), "-lpthread", "-ldl", "-lm", "-o", str(exe)]
        subprocess.run(link, check=True)
        arms["rust"] = str(exe)
        commands.append(dict(kind=kind, role="rust", link=link))
    (output/"clients.json").write_text(json.dumps(products,indent=2)+"\n")
    receipt = dict(issuer=ISSUER, rust_compile=rust, programs=commands,
                   clang=subprocess.check_output([cc,"--version"],text=True).splitlines()[0],
                   rustc=subprocess.check_output([rustc,"--version"],text=True).strip())
    (output/"build.json").write_text(json.dumps(receipt,indent=2)+"\n")
    return products


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo",type=Path,default=ROOT)
    p.add_argument("--products",type=Path,default=ROOT/".research-cache/benchmarks/vector-direct-edits")
    p.add_argument("--sources",type=Path)
    p.add_argument("--staged",action="store_true",help="reuse the public 941042fba source tree")
    p.add_argument("--stage-only",action="store_true")
    p.add_argument("--cc",default=shutil.which(os.environ.get("CC","clang")))
    p.add_argument("--rustc",default="rustc")
    p.add_argument("--lake",default="lake")
    a=p.parse_args()
    source=(a.sources or a.products/"sources").resolve()
    output=a.products.resolve()
    source.mkdir(parents=True,exist_ok=True)
    if not a.staged:
        extract(a.repo.resolve(),ISSUER,SOURCE_FILES,source)
    if a.stage_only:
        print(source)
        return
    native=source/"core/.lake/build/bin/nativeC"
    if not native.exists():
        subprocess.run([a.lake,"build","nativeC"],cwd=source/"core",check=True)
    build_controls(source,output,native,a.cc,a.rustc)


if __name__ == "__main__":
    main()
