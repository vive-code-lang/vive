"""Compare complete psychoacoustic model state and outputs against the original C callback."""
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
    parser.add_argument("--sanitizers", action="store_true")
    args = parser.parse_args()
    stock, link = args.stock.resolve(), args.link.resolve()
    src = stock / "src"
    cfg = dict(v.split("=",1) for v in (stock / "ffbuild/config.mak").read_text().splitlines() if "=" in v)
    with TemporaryDirectory() as work:
        cmd = [*shlex.split(cfg["CC"]), "-std=c17", "-O3", "-fno-math-errno", "-DHAVE_AV_CONFIG_H",
               "-I", stock, "-I", src, "-I", src / "libavcodec", "-I", link, "-I", HERE.parent]
        if args.sanitizers:
            cmd += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"]
        exe = Path(work) / "analysis"
        libs = [stock / "libavcodec/libavcodec.a", stock / "libavutil/libavutil.a",
                *shlex.split(cfg.get("EXTRALIBS-avcodec","")), *shlex.split(cfg.get("EXTRALIBS-avutil",""))]
        subprocess.run([*cmd, HERE / "analysis.c", link / "libvive_aac_encoder_psy.a", *libs, "-o", exe],check=True)
        subprocess.run([exe],check=True)


if __name__ == "__main__":
    main()
