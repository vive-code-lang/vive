#!/usr/bin/env python3
"""Replay the lexical split's original three compiled products and identical size driver."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.build import lake_for
from benchmarks.studies.defradb.fifo_build import git_archive
from experiments.artifacts import inspect_elf

ISSUER = "88b159574a8209a01d81bea86f163d288517e39f"
ARMS = ("owner-index", "direct", "forward")


def call(argv, **kwargs):
    return subprocess.check_output(argv, **kwargs)


def sizes(unit, obj, exe):
    image = inspect_elf(exe)
    return {"generated_c_bytes": unit.stat().st_size, "object_bytes": obj.stat().st_size,
            "text_bytes": next(s["bytes"] for s in image["sections"] if s["name"] == ".text"),
            "whole_elf_bytes": image["file_bytes"]}


def original_inputs():
    maximum = 2**64 - 1
    indices = (0, 1, 3, 4, maximum)
    rows = product((0, 1, 2, 3, 4, 5, maximum), indices, indices, range(2), range(7))
    return "".join(f"{mid} {left} {right} {ordinal + 8 * reverse}\n"
                   for mid, left, right, reverse, ordinal in rows).encode()


def reemit(work, saved):
    issuer = work / "issuer"
    git_archive(ROOT, ISSUER, issuer, "core/Vive", "core/Vive.lean", "core/NativeMain.lean",
                "core/lakefile.toml", "core/lake-manifest.json", "core/lean-toolchain", "core/std",
                "core/bench/typed-slice-loans")
    core = issuer / "core"
    source = core / "bench/typed-slice-loans"
    lake = lake_for(ROOT / "core", None)
    imports = [line.split()[1] for line in (core / "NativeMain.lean").read_text().splitlines()
               if line.startswith("import ")]
    call([lake, "build", *imports], cwd=core)
    measured = {}
    for arm in ARMS:
        folder = work / "reemit" / arm
        folder.mkdir(parents=True, exist_ok=True)
        entry = folder / "witness.vive"
        if arm == "owner-index":
            entry.write_bytes((saved / arm / "witness.vive").read_bytes())
            original = (saved / arm / "owned_halves.vive").read_text().splitlines(keepends=True)
            original[0] = "import " + os.path.relpath(core / "std/vector_transfer.vive", folder) + "\n"
            (folder / "owned_halves.vive").write_text("".join(original))
        else:
            helper, procedure = (("halves.vive", "edit_lexical_halves") if arm == "direct"
                                 else ("forward_pair.vive", "edit_forwarded_halves"))
            imports = (source / "owned_halves.vive", source / "lexical" / helper)
            entry.write_text((source / "witness.vive").read_text()
                             .replace("import owned_halves.vive",
                                      "\n".join("import " + os.path.relpath(p, folder) for p in imports))
                             .replace("call edit_owned_halves<Duty>", f"call {procedure}<Duty>"))
        unit = call([lake, "env", "lean", "--run", "NativeMain.lean", "export", entry, "witness", "vive_shift"],
                    cwd=core)
        (folder / "unit.c").write_bytes(unit)
        if unit != (saved / arm / "unit.c").read_bytes():
            raise ValueError(f"{arm} export differs from the original release product")
        measured[arm] = len(unit)
    return measured


def fresh_products(work, saved, args):
    tape = original_inputs()
    stock = work / "stock.a"
    call([args.rustc, "--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Cpanic=abort",
          saved / "rust/stock_export.rs", "-o", stock])
    runner = work / "rust-control"
    call([args.clang, "-O2", "-Dvive_shift=stock_split", HERE / "size_host.c", stock,
          "-pthread", "-ldl", "-lm", "-o", runner])
    reference = call([runner], input=tape)
    if reference != (saved / "rust-control.txt").read_bytes():
        raise ValueError("the Rust result tape differs from the original 2,450 observations")

    rows = {}
    for tool, cc in (("clang", args.clang), ("gcc", args.gcc)):
        clients = {}
        for arm in ARMS:
            dest = work / tool / arm
            dest.mkdir(parents=True, exist_ok=True)
            unit, obj, exe = saved / arm / "unit.c", dest / "unit.o", dest / "linked"
            flags = [cc, "-O2", "-std=c11", "-I", saved / "runtime"]
            call([*flags, "-c", unit, "-o", obj])
            call([*flags, HERE / "size_host.c", obj, "-o", exe])
            if call([exe], input=tape) != reference:
                raise ValueError(f"{tool} {arm} differs from the Rust control")
            clients[arm] = sizes(unit, obj, exe)
            if arm == "direct":
                longer = dest / "size_host_lexical.c"
                shutil.copyfile(HERE / "size_host.c", longer)
                renamed = dest / "linked-longer"
                call([*flags, longer, obj, "-o", renamed])
                if call([renamed], input=tape) != reference:
                    raise ValueError(f"{tool} longer-basename control changed behavior")
                clients["longer_driver_basename"] = {"basename": longer.name, **sizes(unit, obj, renamed)}
        rows[tool] = {"compiler": call([cc, "--version"], text=True).splitlines()[0], "clients": clients}
    return {"rustc": call([args.rustc, "--version"], text=True).strip(),
            "verified_inputs_per_client": len(reference.splitlines()), "toolchains": rows}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--archive", action="store_true", help="inspect the three recovered original ELF products")
    cli.add_argument("--reemit", action="store_true", help="run the original pinned Core producer and compare its C units")
    cli.add_argument("--check-only", action="store_true", help="run the same bounded non-timing checks")
    cli.add_argument("--clang", default="clang-18")
    cli.add_argument("--gcc", default="gcc-13")
    cli.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    cli.add_argument("--artifacts", type=Path)
    args = cli.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-lexical-size-") as temporary:
        work = args.artifacts.resolve() if args.artifacts else Path(temporary)
        work.mkdir(parents=True, exist_ok=True)
        saved = work / "recorded"
        with tarfile.open(HERE / "original-products.tar.gz") as archive:
            archive.extractall(saved, filter="data")
        receipt = json.loads((saved / "receipt.json").read_text())
        original = {arm: sizes(saved / arm / "unit.c", saved / arm / "unit.o", saved / arm / "linked")
                    for arm in ARMS}
        if original != receipt["cases"]:
            raise ValueError("regraded product extents differ from the retained source receipt")
        result = {"study": "slices-lexical-split-footprint", "host": platform.platform(),
                  "compiler_source": ISSUER, "owner_index_source": receipt["owner_index_source"],
                  "original_clang_products": original}
        if args.reemit:
            result["reissued_c_bytes"] = reemit(work, saved)
        if not args.archive and platform.system() == "Linux":
            result["fresh_linux_products"] = fresh_products(work, saved, args)
        elif not args.archive and not args.reemit:
            cli.error("use --archive for the original ELF sizes or --reemit for the original Core exports on this host")
        text = json.dumps(result, indent=2) + "\n"
        if args.artifacts:
            (work / "report.json").write_text(text)
        print(text, end="")


if __name__ == "__main__":
    main()
