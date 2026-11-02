"""Rebuild the two held-source controls after a full marked study."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[3])]
from benchmarks.studies.ffmpeg.reservation_products import sdk
from marks import observe
from sources import ASSETS, LUT, SOBEL


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--stock-sdk", type=Path, required=True)
    parser.add_argument("--versioned-core", type=Path, required=True)
    parser.add_argument("--after-core", type=Path, required=True)
    parser.add_argument("--lut-report", type=Path, required=True)
    parser.add_argument("--artifacts", type=Path, required=True)
    parser.add_argument("--cc", default="clang-18")
    args = parser.parse_args()
    products = args.cache.resolve() / "board-marked/products"
    dest = args.artifacts.resolve()
    dest.mkdir(parents=True, exist_ok=True)
    source = products / "sobel/versioned/sobel_icl_fma.c"
    unit = dest / "sobel-scalar.c"
    # Disable only the entry to the retained fast version, with the same O3 toolchain.
    unit.write_text(source.read_text().replace("if ((*a7) == 1 && s13 < s14", "if (0 && (*a7) == 1 && s13 < s14", 1))
    obj, exe = unit.with_suffix(".o"), dest / "sobel-scalar"
    subprocess.run([args.cc, "-std=c11", "-O3", "-fPIC", "-fno-math-errno", "-mfma", "-I",
                    args.versioned_core / "runtime", "-include", SOBEL / "vive_sobel.h",
                    "-c", unit, "-o", obj], check=True)
    subprocess.run([args.cc, "-std=c11", "-O2", "-ffp-contract=off", "-I", SOBEL,
                    ASSETS / "hd_row.c", obj, "-lm", "-o", exe], check=True)
    frame_dir = products / "sobel/frames"
    rows = [dict(control="scalar entry", **observe([exe, frame_dir / "1920x1080-gray.raw",
                frame_dir / "1920x1080-gray-auto-whole-stock.raw"], dest / "sobel.cg"))]
    reference = json.loads(args.lut_report.read_text())["observations"]
    selected = [r for r in reference if r["stage"] == "after" and r["placement"] == "local"
                and r["pixel"] in ("rgb24", "rgba64le")]
    provider = products / "lut/after/local/provider"
    upstream = args.stock_sdk.resolve()
    for name, flag in [("packed", "1"), ("components", "0")]:
        stage = dest / name
        include = stage / "include"
        shutil.copytree(provider / "include", include, dirs_exist_ok=True)
        adapter = include / "lut_adapter.h"
        adapter.write_text(adapter.read_text().replace("typedef struct {", '#include "component_control.h"\n\ntypedef struct {', 1))
        shutil.copyfile(ASSETS / "component_control.h", include / "component_control.h")
        source = args.cache.resolve() / "board-marked/source/slice-unified"
        objects = sdk.registered_units(upstream, (upstream / "src").resolve(), stage, ["libavfilter/vf_lut"],
            [source / LUT / "ffmpeg.patch"], ["-I" + str(include), "-I" + str(args.after_core / "runtime"),
                                              "-DCONFIG_LIBVIVE_LUT=1", "-DLUT_PACKED_CONTROL=" + flag])
        binary = stage / "ffmpeg_g"
        sdk.link_tool(upstream, "ffmpeg", binary, objects, [provider / "libvive_lut.a"], stage / "build.log", symbols=True)
        for r in selected:
            index = next(i for i, arg in enumerate(r["argv"]) if arg.endswith("/ffmpeg_g"))
            output = stage / (r["pixel"] + ".raw")
            command = [binary, *r["argv"][index+1:-1], output]
            result = observe(command, output.with_suffix(".cg"), marker=r["marker"])
            if output.read_bytes() != Path(r["argv"][-1]).read_bytes():
                raise RuntimeError(f"{name} differs from the checked {r['pixel']} output")
            rows.append(dict(control=name, pixel=r["pixel"], output_bytes=output.stat().st_size, **result))
    (dest / "report.json").write_text(json.dumps(rows, indent=2) + "\n")


if __name__ == "__main__":
    main()
