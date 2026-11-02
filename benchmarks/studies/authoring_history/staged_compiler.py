"""Reissue the original DPX/VC-3 staged results and count the actual compiler's guest instructions."""
import argparse
import gzip
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from issuers import original_core

DATA = HERE / "sources/staged-compiler"
SOURCES = HERE / "sources/staged"
BEFORE = "867d64c783cb923b98d39b231ef5f49c64787651"
AFTER = "499af893d0e5b5268740c15f14ef74ca9181c8ea"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_AUTHORING_CACHE", "/tmp/vive-authoring-history")))
    p.add_argument("--old-core", type=Path)
    p.add_argument("--new-core", type=Path)
    p.add_argument("--lake", default="lake")
    p.add_argument("--cc", default="clang-18")
    p.add_argument("--valgrind", default="valgrind")
    p.add_argument("--out", type=Path)
    p.add_argument("--raw-dir", type=Path, help="retain the issued C, headers, ELF objects and six original-format Callgrind dumps")
    args = p.parse_args()
    if platform.system() != "Linux":
        p.error("the original whole-compiler Callgrind Ir and ELF object observations require Linux")
    old = original_core(args.cache, BEFORE, BEFORE, lake=args.lake, existing=args.old_core)
    new = original_core(args.cache, AFTER, AFTER, lake=args.lake, existing=args.new_core)
    original = json.loads((DATA / "original.json").read_text())
    rows = []
    with tempfile.TemporaryDirectory(prefix="vive-staged-compiler-") as tmp:
        work = Path(tmp)
        shutil.copytree(DATA / "stdlib", work / "core/std")
        for port, module, main, neighbor in (("dpx", "header", "dpx_header", "dpx_write_header"),
                                              ("dnxhd", "rows", "dnxhd_decode_rows", "dnxhd_row_offset")):
            folder = work / "ports/ffmpeg" / port
            folder.mkdir(parents=True)
            if port == "dnxhd":
                for filename in ("fields.vive", "header.vive"):
                    shutil.copyfile(DATA / filename, folder / filename)
            source = folder / (module + ".vive")
            for role, core, form in (("stock", old, "original"), ("same-source", new, "original"), ("staged", new, "proposed")):
                shutil.copyfile(SOURCES / (main + "-" + form + ".vive"), source)
                env = {**os.environ, "VIVE_STDLIB": str(work / "core/std")}
                native = core / ".lake/build/bin/nativeC"
                products = work / "products" / port / role
                products.mkdir(parents=True)
                main_sym, next_sym = "vive_" + main, "vive_" + neighbor
                value_roots = ["--value-root", main_sym]
                if port == "dnxhd":
                    value_roots.extend(("--value-root", next_sym))
                subprocess.run([native, "export-many", source, products, main, main_sym, neighbor, next_sym,
                                *value_roots], env=env, check=True)
                exports = {}
                for name in (main, neighbor):
                    unit = products / ("vive_" + name)
                    expected = original["programs"][form][name]
                    subprocess.run([args.cc, "-std=c17", "-O3", "-fPIC", "-ffunction-sections", "-fdata-sections",
                                    "-I", core / "runtime", "-c", unit.with_suffix(".c"), "-o", unit.with_suffix(".o")], check=True)
                    actual = {ext: unit.with_suffix(ext).stat().st_size for ext in expected}
                    for ext in set(expected) & {".c", ".h"}:
                        control = DATA / (unit.name + ext + ".gz")
                        if form == "original" and (DATA / ("original-" + control.name)).exists():
                            control = DATA / ("original-" + control.name)
                        frozen = gzip.decompress(control.read_bytes())
                        if frozen != unit.with_suffix(ext).read_bytes():
                            raise ValueError(f"original generated {ext} changed for {role}/{name}")
                    exports[name] = {"actual": actual, "original": expected}
                counters = work / (port + "-" + role + ".cg")
                emitted = work / "profiled"
                emitted.mkdir(exist_ok=True)
                subprocess.run([args.valgrind, "--tool=callgrind", "--cache-sim=no", "--branch-sim=no",
                                "--callgrind-out-file=" + str(counters), native, "export-many", source, emitted,
                                main, main_sym, "--value-root", main_sym], env=env, cwd=work, check=True, stderr=subprocess.PIPE)
                dump = counters.read_text()
                if not re.search(r"^events: Ir$", dump, re.M):
                    raise ValueError("the original compiler observer requires Callgrind Ir")
                ir = int(re.search(r"^summary: (\d+)$", dump, re.M)[1])
                rows.append({"application": port, "role": role, "compiler_guest_ir": ir,
                             "original_compiler_guest_ir": original["whole_compiler_Ir"][port][role], "exports": exports})
        if args.raw_dir:
            shutil.copytree(work / "products", args.raw_dir / "products", dirs_exist_ok=True)
            for dump in work.glob("*.cg"):
                shutil.copyfile(dump, args.raw_dir / dump.name)
    report = {"before": BEFORE, "after": AFTER, "rows": rows}
    text = json.dumps(report, indent=2) + "\n"
    if args.out:
        args.out.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
