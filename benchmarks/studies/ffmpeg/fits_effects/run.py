#!/usr/bin/env python3
"""Reissue five signed-16 FITS row workers and observe their refusal effects and ELF sections."""
import argparse
import gzip
import hashlib
import json
import os
import platform
import shutil
import subprocess
import sys
import tempfile
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
RESERVATIONS = HERE.parent / "reservation_products"
sys.path.insert(0, str(RESERVATIONS))
from prepare import issuer_lock, stage_issuer

FORMS = ("flat", "record", "eager", "guarded")
SOURCE = json.loads((HERE / "sources.json").read_text())
SAMPLE = json.loads((RESERVATIONS / "image_rows/fits-signed16/study.json").read_text())["sample"]
ORIGINAL = json.loads(gzip.decompress((HERE / "evidence/original.json.gz").read_bytes()))


def compiler(args, cache):
    if args.native_c:
        return args.native_c.resolve()
    tree = stage_issuer(args.repo, cache / "issuer-27ee0da8", "27ee0da8")
    core = tree / "core"
    native = core / ".lake/build/bin/nativeC"
    with issuer_lock(cache / "build-27ee0da8"):
        if not native.is_file():
            subprocess.run([args.lake, "build", "nativeC"], cwd=core, check=True)
    return native


def pixels(args, cache):
    image = args.input or cache / SAMPLE["file"]
    if not image.is_file():
        with urllib.request.urlopen(SAMPLE["url"], timeout=30) as stream:
            data = stream.read()
        if len(data) != SAMPLE["bytes"] or hashlib.sha256(data).hexdigest() != SAMPLE["sha256"]:
            raise ValueError("download differs from the recorded FFmpeg FATE image")
        image.write_bytes(data)
    data = image.read_bytes()
    if len(data) != SAMPLE["bytes"] or hashlib.sha256(data).hexdigest() != SAMPLE["sha256"]:
        raise ValueError("input differs from the recorded FFmpeg FATE image")
    start = SAMPLE["offset"]
    return data[start:start + 2 * SAMPLE["pixels"]]


def inputs(repo, directory, image):
    for name, (revision, path) in SOURCE["project"].items():
        destination = directory / "project" / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(subprocess.check_output(["git", "-C", repo, "show", revision + ":" + path]))
    for form in FORMS:
        (directory / form).mkdir(exist_ok=True)
        shutil.copyfile(HERE / "controls" / (form + ".vive"), directory / form / "row.vive")
    shutil.copyfile(HERE / "witness.c", directory / "witness.c")
    shutil.copyfile(HERE / "guarded-witness.c", directory / "guarded/witness.c")
    (directory / "signed16-be.pixels").write_bytes(image)


def observe(args, cache, work):
    source = work / "input"
    issued = work / "issued"
    sections = work / "sections"
    image = pixels(args, cache)
    inputs(args.repo, source, image)
    native = compiler(args, cache)
    output = subprocess.check_output(
        [sys.executable, "-I", HERE / "receiver.py", source, native, issued], text=True
    )
    (work / "witnesses.txt").write_text(output)
    if output.splitlines() != ORIGINAL["witnesses"]:
        raise ValueError("FITS frame, floating-point or refusal observations differ from the original witnesses")
    extents = json.loads(subprocess.check_output(
        [sys.executable, "-I", HERE / "object_sections.py", issued, sections], text=True
    ))
    for form, expected in ORIGINAL["sections"].items():
        for section in (".text", ".rodata.cst8"):
            if (sections / (form + section)).read_bytes() != bytes.fromhex(expected[section]):
                raise ValueError(f"{form} {section} differs from the original Clang 18 object")
        relocations = (sections / (form + ".relocations")).read_text()
        if relocations.split() != expected["relocations"].split():
            raise ValueError(f"{form} relocations differ from the original Clang 18 object")
    if extents != ORIGINAL["extents"]:
        raise ValueError("generated C, ELF section or relocatable object extents differ")
    result = {
        "reference_issuer": SOURCE["issuer"],
        "compiler": str(native),
        "compiler_source": None if args.native_c else SOURCE["issuer"],
        "host": platform.platform(),
        "clang": subprocess.check_output(["clang-18", "--version"], text=True).splitlines()[0],
        "image_bytes": len(image),
        "image_pixels": SAMPLE["pixels"],
        "rounding_modes_per_witness": 4,
        "focused_comparisons": {"fixed_flat_record": 2496, "fixed_flat_record_guarded": 3744},
        "witnesses": output.splitlines(),
        "extents": extents,
        "original_instruction_constant_and_relocation_records_matched": list(ORIGINAL["sections"]),
    }
    (work / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_FFMPEG_CACHE", tempfile.gettempdir())))
    parser.add_argument("--input", type=Path, help="complete public x0cj010ct_d0h.fit image")
    parser.add_argument("--artifacts", type=Path, help="retain the five issued C/ELF units, sections and witness output")
    parser.add_argument("--native-c", type=Path, help="use an already built original issuer")
    parser.add_argument("--lake", default="lake")
    args = parser.parse_args()
    cache = args.cache.resolve() / "fits-row-effects"
    cache.mkdir(parents=True, exist_ok=True)
    if args.artifacts:
        work = args.artifacts.resolve()
        work.mkdir(parents=True, exist_ok=True)
        observe(args, cache, work)
    else:
        with tempfile.TemporaryDirectory(prefix="observe-", dir=cache) as temporary:
            observe(args, cache, Path(temporary))


if __name__ == "__main__":
    main()
