"""Compare MPS band expansion, history mutations and dequantized output against pinned FFmpeg."""
import argparse
from pathlib import Path
import shlex
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("link", type=Path)
    parser.add_argument("--archive", default="libvive_aac_mps.a")
    parser.add_argument("--sanitizers", action="store_true")
    args = parser.parse_args()
    stock, link = args.stock.resolve(), args.link.resolve()
    src = stock / "src"
    c = (src / "libavcodec/aac/aacdec_usac_mps212.c").read_text()
    begin, end = c.index("static void coarse_to_fine"), c.index("static void fine_to_coarse")
    freq, ec = c.index("static int get_freq_strides"), c.index("int ff_aac_ec_data_dec")
    original = c[begin:end] + c[freq:ec] + c[c.index("static void create_mapping"):]
    original = original.replace("get_freq_strides(", "original_strides(").replace(
        "ff_aac_map_index_data(", "original_map(")
    config = dict(v.split("=",1) for v in (stock / "ffbuild/config.mak").read_text().splitlines() if "=" in v)
    with TemporaryDirectory() as work:
        out = Path(work)
        (out / "stock_index.inc").write_text(original)
        cmd = [*shlex.split(config["CC"]), "-std=c17", "-O2", "-DHAVE_AV_CONFIG_H",
               "-I", stock, "-I", src, "-I", link, "-I", HERE.parent, "-I", out]
        if args.sanitizers:
            cmd.extend(("-fsanitize=address,undefined", "-fno-sanitize-recover=all"))
        libs = [stock / "libavutil/libavutil.a", *shlex.split(config.get("EXTRALIBS-avutil", ""))]
        subprocess.run([*cmd, HERE / "index.c", link / args.archive, *libs, "-o", out / "index"], check=True)
        subprocess.run([out / "index"], check=True)


if __name__ == "__main__":
    main()
