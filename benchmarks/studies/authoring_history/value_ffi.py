"""Reissue the original C value-return ABI and the twelve ordinary R46 provider projections."""
import argparse
import contextlib
import io
import importlib.util
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
import sys
sys.path.insert(0, str(HERE))
from issuers import original_core

SOURCE = HERE / "sources/value-result"
PUBLIC = "8d6856fa5215cbe97fb309e636dbb5079051fecf"


def operator(name):
    spec = importlib.util.spec_from_file_location("original_" + name, SOURCE / (name + ".py"))
    tool = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(tool)
    return tool


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_AUTHORING_CACHE", "/tmp/vive-authoring-history")))
    p.add_argument("--old-core", type=Path)
    p.add_argument("--new-core", type=Path)
    p.add_argument("--lake", default="lake")
    p.add_argument("--cc", default="clang-18")
    p.add_argument("--out", type=Path)
    p.add_argument("--raw-dir", type=Path, help="retain the genuine direct clients and ordinary generated units")
    args = p.parse_args()
    if platform.system() != "Linux":
        p.error("the original linked ELF footprint and fatal-sanitizer client require Linux")
    spec = json.loads((SOURCE / "expectations.json").read_text())
    first = SOURCE / "base-8d6856fa.patch.gz"
    old = original_core(args.cache, spec["old"], PUBLIC, [first], args.lake, args.old_core)
    new = original_core(args.cache, spec["new"], PUBLIC, [first, SOURCE / "value-result.patch.gz"], args.lake, args.new_core)
    native = new / ".lake/build/bin/nativeC"
    os.environ["CC"] = args.cc
    os.environ["VIVE_STDLIB"] = str(new / "std")
    with tempfile.TemporaryDirectory(prefix="vive-value-ffi-") as tmp:
        work = Path(tmp)
        project = work / "project"
        project.mkdir()
        shutil.copytree(SOURCE / "ports", project / "ports")
        (project / "core").symlink_to(new, target_is_directory=True)
        with contextlib.redirect_stdout(io.StringIO()):
            direct = operator("qualify").qualify(native, new / "runtime", SOURCE / "results.vive",
                                                 SOURCE / "sequence.vive", work / "direct")
            operator("compat").compare(old / ".lake/build/bin/nativeC", native, project, SOURCE / "sequence.vive", work / "regular")
        cells = {}
        for label, expected in spec["regular"].items():
            folder = work / "regular" / label
            arms = {}
            for arm in ("old", "new"):
                parts = {"c": (folder / arm / "generated.c").read_bytes(),
                         "o": (folder / arm / "unit.o").read_bytes()}
                arms[arm] = parts
            if arms["old"] != arms["new"]:
                raise ValueError(f"ordinary provider output changed in {label}")
            cells[label] = {"c_bytes": len(arms["new"]["c"]), "object_bytes": len(arms["new"]["o"]),
                            "original_c_bytes": expected["c_bytes"], "original_object_bytes": expected["object_bytes"]}
        listing = subprocess.check_output(["nm", "-S", "--defined-only", work / "direct/O2"], text=True)
        symbols = {parts[-1]: int(parts[1], 16) for row in listing.splitlines()
                   if len(parts := row.split()) == 4 and parts[-1] in spec["symbols"]}
        if args.raw_dir:
            shutil.copytree(work / "direct", args.raw_dir / "direct", dirs_exist_ok=True)
            shutil.copytree(work / "regular", args.raw_dir / "regular", dirs_exist_ok=True)
        if set(symbols) != set(spec["symbols"]):
            raise ValueError("missing original linked value-return symbols")
    result = {"old": spec["old"], "new": spec["new"], "regular_exports": cells,
              "linked_o2_text_bytes": symbols, "original_linked_o2_text_bytes": spec["symbols"],
              "direct_client": direct}
    text = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
