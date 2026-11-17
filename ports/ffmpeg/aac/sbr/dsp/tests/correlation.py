"""Compare Surface energy and covariance callbacks against the stock decoder's selected DSP."""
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
    parser.add_argument("--archive", default="libvive_aac_sbr.a")
    parser.add_argument("--sanitizers", action="store_true")
    args = parser.parse_args()
    stock, link = args.stock.resolve(), args.link.resolve()
    variables = dict(line.split("=", 1) for line in (stock / "ffbuild/config.mak").read_text().splitlines()
                     if "=" in line)
    cc = shlex.split(variables["CC"])
    libs = [stock / "libavcodec/libavcodec.a", stock / "libavutil/libavutil.a"]
    for field in ("EXTRALIBS-avcodec", "EXTRALIBS-avutil"):
        libs.extend(shlex.split(variables.get(field, "")))
    with TemporaryDirectory() as work:
        for fixed in range(2):
            exe = Path(work) / f"correlation-{fixed}"
            cmd = [*cc, "-std=c17", "-O2", "-DHAVE_AV_CONFIG_H", f"-DUSE_FIXED={fixed}",
                   "-I", stock, "-I", stock / "src", "-I", link]
            if args.sanitizers:
                cmd.extend(("-fsanitize=address,undefined", "-fno-sanitize-recover=all"))
            subprocess.run([*cmd, HERE / "correlation.c", link / args.archive, *libs, "-o", exe], check=True)
            subprocess.run([exe], check=True)


if __name__ == "__main__":
    main()
