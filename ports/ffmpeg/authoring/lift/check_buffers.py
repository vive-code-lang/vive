"""Run unedited buffered lifts against the configured stock FFmpeg library."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1])]
from buffers import lift_buffers
from native_exports import export_sources


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", required=True, type=Path)
    parser.add_argument("--stock", required=True, type=Path)
    parser.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    includes = ["-I" + str(args.source), "-I" + str(args.stock)]
    with tempfile.TemporaryDirectory() as directory:
        out = Path(directory)
        declarations, c = [], []
        cases = [(args.source / "libavutil" / (name + ".c"),
                  json.loads((HERE / "cases" / (name + ".json")).read_text())) for name in ("rc4", "fixed_dsp", "tea", "xtea", "blowfish")]
        lanes = HERE / "cases/layout.h"
        cases.append((lanes, [{"function": "lane", "name": "lane", "views": {"p": "data"}},
                              {"function": "lane", "name": "missing_lane", "views": {"p": None}},
                              {"function": "signed_results", "name": "signed_results", "views": {"out": "values"}}]))
        try:
            lift_buffers(lanes, [{"function": "volatile_lane", "name": "read", "views": {"p": "data"}}],
                         args.cc, includes)
        except ValueError as e:
            if "volatile unsigned int" not in str(e):
                raise
        else:
            raise AssertionError("volatile C read accepted as an ordinary byte read")
        for origin, specs in cases:
            source = out / (origin.stem + ".vive")
            source.write_text(lift_buffers(origin, specs, args.cc,
                                           ["-std=c11", "-Wno-pointer-sign", *includes],
                                           output=source, stdlib=args.core / "std"))
            emitted = export_sources(args.core / ".lake/build/bin/nativeC", out,
                                     [(source, [s["name"] for s in specs])])
            for unit in emitted:
                name = "vive_" + unit.stem
                prototype = re.search(r"^bool " + name + r"\([^)]*\)", unit.read_text(), re.M)
                declarations.append(prototype.group() + ";")
            c.extend(emitted)
        (out / "checked.h").write_text("\n".join(declarations))
        subprocess.run([args.cc, "-std=c11", "-O2", "-I", out, "-I", args.core / "runtime",
                        *includes, HERE / "cases" / "buffers.c", HERE / "cases" / "blocks.c", *c, args.stock / "libavutil/libavutil.a",
                        "-lm", "-pthread", "-o", out / "compare"], check=True)
        subprocess.run([out / "compare"], check=True)
