"""Generate FFmpeg's immutable H.266 arrays from checked Surface on the build host."""
import argparse
import ctypes
from dataclasses import dataclass
from math import prod
import os
from pathlib import Path
import shlex
import subprocess
import tempfile
from upstream.registration import checked_tables

HERE = Path(__file__).resolve().parent


@dataclass(frozen=True)
class Table:
    name: str
    c_type: str
    shape: tuple
    worker: str = ""
    args: tuple = ()


TABLES = {
    "scans": (
        Table("diag_scan_x", "uint8_t", (5, 5, 256), "scan", (0,)),
        Table("diag_scan_y", "uint8_t", (5, 5, 256), "scan", (1,)),
        Table("scaling_pred_8", "uint8_t", (64,), "constant", (8,)),
        Table("scaling_pred_16", "uint8_t", (64,), "constant", (16,)),
        Table("scaling_list0", "int", (64,), "constant", (0,)),
    ),
    "transforms": tuple(Table(f"{family}_{n}x{n}", "int8_t", (n, n), "matrix", (n, sine))
                        for sine, family in enumerate(("dct8", "dst7")) for n in (4, 8, 16, 32)) + (
        Table("lfnst_8x8", "int8_t", (4, 2, 16, 48)),
        Table("lfnst_4x4", "int8_t", (4, 2, 16, 16)),
        Table("lfnst_tr_set_index", "uint8_t", (95,), "lfnst_modes"),
    ),
    "filters": (
        Table("alf_fix_filt_coeff", "int16_t", (64, 12)),
        Table("alf_class_to_filt_map", "uint8_t", (16, 25)),
        Table("alf_aps_class_to_filt_map", "uint8_t", (25,), "identity"),
        Table("inter_luma_filters", "int8_t", (7, 16, 8), "interpolation", (0,)),
        Table("inter_chroma_filters", "int8_t", (3, 32, 4), "interpolation", (1,)),
        Table("inter_luma_dmvr_filters", "int8_t", (16, 2), "bilinear"),
    ),
}


def initializer(values, shape, level=0):
    if len(shape) == 1:
        return "{ " + ", ".join(str(next(values)) for _ in range(shape[0])) + " }"
    indent = "    " * (level + 1)
    rows = (indent + initializer(values, shape[1:], level + 1) for _ in range(shape[0]))
    return "{\n" + ",\n".join(rows) + "\n" + "    " * level + "}"


def generator(native, runtime, work):
    names = sorted({t.worker for group in TABLES.values() for t in group if t.worker})
    entries = [arg for n in names for arg in ("vvt_" + n, "vive_vvt_" + n)]
    subprocess.run([native, "export-many", HERE / "generate.vive", work, *entries], check=True)
    host = work / "tablegen.so"
    cc = shlex.split(os.environ.get("HOSTCC", "cc"))
    subprocess.run([*cc, "-std=c11", "-O2", "-fPIC", "-shared", "-I", runtime,
                    *(work / ("vive_vvt_" + n + ".c") for n in names), "-o", host], check=True)
    return ctypes.CDLL(str(host))


def evaluate(host, table):
    buffer = (ctypes.c_uint8 * prod(table.shape))()
    args = [buffer, len(buffer)]
    signature = [ctypes.POINTER(ctypes.c_uint8), ctypes.c_size_t]
    if table.worker == "scan":
        scratch = (ctypes.c_uint8 * 256)()
        args += [scratch, len(scratch)]
        signature += signature
    fn = getattr(host, "vive_vvt_" + table.worker)
    fn.argtypes = [*signature, *([ctypes.c_uint64] * len(table.args))]
    fn.restype = ctypes.c_bool
    if not fn(*args, *table.args):
        raise RuntimeError(f"could not materialize {table.name}")
    return buffer


def library(out, native, cc, runtime):
    directory = out / "vvc_tables"
    directory.mkdir(parents=True, exist_ok=True)
    literal = {name: data for module in ("nonseparable.vive", "alf.vive")
               for name, _, data in checked_tables(native, HERE / module)}
    with tempfile.TemporaryDirectory(dir=out) as temp:
        host = generator(native, runtime, Path(temp))
        for section, tables in TABLES.items():
            rows = ["/* SPDX-License-Identifier: LGPL-2.1-or-later */", "#include <stdint.h>"]
            for table in tables:
                name = "ff_vvc_" + table.name
                data = evaluate(host, table) if table.worker else literal[name]
                signed = table.c_type.startswith("int")
                values = (v - 256 if signed and v >= 128 else v for v in data)
                shape = "".join(f"[{size}]" for size in table.shape)
                rows.append(f"const {table.c_type} {name}{shape} = {initializer(values, table.shape)};")
            (directory / (section + ".h")).write_text("\n\n".join(rows) + "\n")
    return directory


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    a = p.parse_args()
    print(library(a.output.resolve(), a.core / ".lake/build/bin/nativeC", None, a.core / "runtime"))
