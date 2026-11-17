"""Compare the complete psychoacoustic model state and allocation history against pinned FFmpeg."""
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
    parser.add_argument("--archive", default="libvive_aac_encoder_psy.a")
    parser.add_argument("--sanitizers", action="store_true")
    args = parser.parse_args()
    stock, link = args.stock.resolve(), args.link.resolve()
    src = stock / "src"
    body = (src / "libavcodec/aacpsy.c").read_text()
    clean = body[:body.index("/**\n * IIR filter used in block switching decision")]
    clean += body[body.index("static av_cold void psy_3gpp_end"):body.index("static void lame_apply_block_type")]
    clean = clean.replace("psy_3gpp_init(", "stock_init(").replace("psy_3gpp_end(", "stock_end(")
    cfg = dict(s.split("=", 1) for s in (stock / "ffbuild/config.mak").read_text().splitlines() if "=" in s)
    with TemporaryDirectory() as work:
        out = Path(work)
        (out / "stock_init.inc").write_text(clean)
        cmd = [*shlex.split(cfg["CC"]), "-std=c17", "-O2", "-DHAVE_AV_CONFIG_H",
               "-I", stock, "-I", src, "-I", src / "libavcodec", "-I", link, "-I", HERE.parent, "-I", out]
        if args.sanitizers:
            cmd.extend(("-fsanitize=address,undefined", "-fno-sanitize-recover=all"))
        subprocess.run([*cmd, HERE / "init.c", link / args.archive, stock / "libavutil/libavutil.a",
                        *shlex.split(cfg.get("EXTRALIBS-avutil", "")), "-o", out / "init"], check=True)
        subprocess.run([out / "init"], check=True)


if __name__ == "__main__":
    main()
