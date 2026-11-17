"""Compare checked AVC intra prediction with the original FFmpeg decoder and diagnostics."""
import argparse
import shlex
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[3] / "core"


def compare(stock, native, cc, entropy):
    src = (stock / "src").resolve()
    source = (src / f"libavcodec/h264_{entropy}.c").read_text()
    macroblock = source.index(f"int ff_h264_decode_mb_{entropy}(")
    field = source.index("    fill_decode_caches(h, sl, mb_type);", macroblock)
    if entropy == "cabac":
        start = source.index("    if( IS_INTRA( mb_type ) ) {", field)
        end = source.index("} else if( partition_count == 4 )", start)
        worker, root = HERE / "intra_prediction.vive", "avc_cabac_intra_prediction"
    else:
        start = source.index("    if(IS_INTRA(mb_type)){", field)
        end = source.index("}else if(partition_count==4){", start)
        worker, root = HERE.parent / "avc_cavlc_intra/prediction.vive", "avc_cavlc_intra"
    libs = [stock / f"lib{name}/lib{name}.a" for name in ("avcodec", "avutil")]
    config = (stock / "ffbuild/config.mak").read_text().splitlines()
    for name in ("avcodec", "avutil"):
        line = next(line for line in config if line.startswith(f"EXTRALIBS-{name}="))
        libs.extend(shlex.split(line.partition("=")[2]))
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        # Expose the caller's local mb_type at the original early exits.
        branch = source[start:end].replace("return -1;", "goto invalid;") + "}\n"
        (out / "original_intra_branch.inc").write_text(branch)
        with (out / "worker.c").open("w") as fd:
            subprocess.run([native, "export", worker, root, "vive_" + root, "--trust-foreign-module", worker],
                           stdout=fd, check=True)
        includes = (stock, src, src / "libavcodec", HERE, HERE.parent, HERE.parent / "intra_modes", worker.parent,
                    CORE / "runtime", out)
        cmd = [cc, "-O2", "-std=c17", "-DHAVE_AV_CONFIG_H", "-DTRACE",
               *(word for path in includes for word in ("-I", path))]
        if entropy == "cavlc":
            cmd.append("-DTEST_CAVLC")
        subprocess.run([*cmd, HERE / "intra_prediction_check.c", out / "worker.c", *libs,
                        "-o", out / "compare"], check=True)
        subprocess.run([out / "compare"], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="configured, unmodified FFmpeg build")
    parser.add_argument("--native", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--entropy", choices=("cabac", "cavlc"), default="cabac")
    args = parser.parse_args()
    compare(args.stock.resolve(), args.native.resolve(), args.cc, args.entropy)
