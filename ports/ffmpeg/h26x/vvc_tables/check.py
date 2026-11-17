"""Compare all table bytes, native declarations, linker sizes and VVC decoded frames."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shlex
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.vvc_parser.check import fate_targets
from h26x.vvc_tables.build import TABLES
from qoi_upstream_check import link_line

NAMES = tuple("ff_vvc_" + t.name for section in TABLES.values() for t in section)


def image(build, work, cc):
    src, exe = work / "dump.c", work / "dump"
    # Use the upstream ABI declarations as the sizing oracle, independently
    # of the shape metadata used to render the generated C initializers.
    rows = [f"    DUMP({name});" for name in NAMES]
    src.write_text('#include <stdio.h>\n#include "libavcodec/vvc/data.h"\n'
                   '#define DUMP(x) do { uint64_t n = sizeof(x); fwrite(&n,sizeof(n),1,stdout); '
                   'fwrite((x),1,sizeof(x),stdout); } while(0)\nint main(void) {\n' +
                   "\n".join(rows) + "\n    return ferror(stdout);\n}\n")
    obj = work / "dump.o"
    subprocess.run([cc, "-std=c11", "-I", build, "-I", build / "src", "-c", src, "-o", obj], check=True)
    args = [x for x in link_line(build) if not x.endswith(".o")]
    args.insert(1, obj)
    args[args.index("-o") + 1] = exe
    subprocess.run(args, cwd=build, check=True)
    output = subprocess.check_output([exe])
    arrays = {}
    at = 0
    for name in NAMES:
        size, = struct.unpack_from("=Q", output, at)
        at += 8
        arrays[name] = output[at:at+size]
        at += size
    if at != len(output):
        raise ValueError("incomplete VVC table image")
    return arrays


def definitions(build, cc):
    options = (build / "ffbuild/config.mak").read_text().splitlines()
    cfg = next(s.split("=", 1)[1] for s in options if s.startswith("FFMPEG_CONFIGURATION="))
    include = [x for flag in shlex.split(cfg) if flag.startswith("--extra-cflags=")
               for x in shlex.split(flag.split("=", 1)[1])]
    preprocessed = subprocess.check_output(
        [cc, "-E", "-P", "-DHAVE_AV_CONFIG_H", "-I", build, "-I", build / "src", *include,
         build / "src/libavcodec/vvc/data.c"], text=True)
    found = dict((m[2], m[0]) for m in re.finditer(
        r"^const\s+(u?int(?:8_t|16_t)?)\s+(ff_vvc_\w+)\s*\[[^;]*?=\s*\{[^;]*?\};", preprocessed, re.M))
    return "#include <stdint.h>\n" + "\n".join(found[name] for name in NAMES)


def symbol_sizes(build, work, cc):
    obj = build / "libavcodec/vvc/data.o"
    native = subprocess.check_output(["nm", "-g", "-P", obj], text=True)
    symbols = {line.split()[0].lstrip("_") for line in native.splitlines() if line.split()}
    if not set(NAMES) <= symbols:
        raise ValueError(f"registered FFmpeg object lacks {set(NAMES)-symbols}")
    if obj.read_bytes()[:4] != b"\x7fELF":
        # Mach-O does not record per-symbol sizes. Compile the same preprocessed
        # definitions to an ELF object whose linker symbols carry exact sizes.
        obj = work / "table-layout.o"
        subprocess.run([os.environ.get("CLANG", "clang"), "-target", "x86_64-unknown-linux-gnu",
                        "-ffreestanding", "-std=c11", "-x", "c", "-c", "-", "-o", obj],
                       input=definitions(build, cc), text=True, check=True)
    table = {}
    names = subprocess.check_output(["nm", "-g", "-P", "-S", obj], text=True)
    for row in names.splitlines():
        words = row.split()
        if words and words[0] in NAMES:
            table[words[0]] = (words[1], int(words[3], 16))
    return table


def check(stock, checked, samples, cc):
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        rows = []
        for build in (stock, checked):
            cfg = (build / "config.h").read_text()
            if ("#define CONFIG_LIBVIVE_VVC_TABLES 1" in cfg) != (build == checked):
                raise ValueError(f"{build} has the wrong VVC table selection")
            arrays, sizes = image(build, work, cc), symbol_sizes(build, work, cc)
            for name, values in arrays.items():
                if sizes.get(name) != ("R", len(values)):
                    raise ValueError(f"{name}: expected a {len(values)}-byte read-only data symbol, got {sizes.get(name)}")
            rows.append(arrays)
        elements = 0
        for table in (t for group in TABLES.values() for t in group):
            name = "ff_vvc_" + table.name
            a, b = [r[name] for r in rows]
            if a != b:
                at = next(i for i, (x, y) in enumerate(zip(a, b)) if x != y)
                raise ValueError(f"{name}: first differing byte {at}, {a[at]} != {b[at]}")
            unit = {"uint8_t": 1, "int8_t": 1, "int16_t": 2, "int": struct.calcsize("i")}[table.c_type]
            elements += len(a) // unit
        print(f"{len(NAMES)} immutable ABI symbols, {elements} elements and {sum(map(len, rows[0].values()))} bytes match, including scan padding")
        targets = list(fate_targets((stock / "src").resolve(), samples))
        def frame(case):
            name, options = case
            directory = work / name
            reports = directory / "tests/data/fate"
            reports.mkdir(parents=True)
            subprocess.run([stock / "src/tests/fate-run.sh", "fate-" + name, samples, "", checked,
                            shlex.join(["framecrc", *map(str, options)])], cwd=directory, check=True)
            if (reports / (name + ".rep")).read_text().split(":")[:2] != [name, "0"]:
                raise ValueError(f"incomplete FATE result for {name}")
        with ThreadPoolExecutor() as pool:
            list(pool.map(frame, targets))
        print(f"{len(targets)} official VVC decoded-frame references matched")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples"):
        p.add_argument(name, type=Path)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = p.parse_args()
    check(a.stock.resolve(), a.checked.resolve(), a.samples.resolve(), a.cc)
