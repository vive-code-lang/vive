"""Compare a checked FLAC channel plan with the actual configured stock encoder."""
import argparse
from pathlib import Path
import shlex
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
CORE = HERE.parents[3] / "core"


def stock_compiler(stock, cc=None):
    source = (stock / "src").resolve()
    config = dict(line.split("=", 1) for line in (stock / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line)
    compiler = [*shlex.split(cc or config["CC"]), "-DHAVE_AV_CONFIG_H", "-DBUILDING_avcodec=1",
                "-I", stock, "-I", source]
    names = ["avcodec", *config["avcodec_FFLIBS"].split()]
    libraries = [stock / ("lib" + name) / ("lib" + name + ".a") for name in names]
    flags = [flag for name in names for flag in shlex.split(config["EXTRALIBS-" + name])]
    return compiler, [*libraries, *flags]


def compare(stock, native, directory):
    compiler, link = stock_compiler(stock)
    shared = HERE.parents[1] / "lpc"
    unit = directory / "model.c"
    with unit.open("wb") as sink:
        subprocess.run([native, "export", HERE / "model.vive",
                        "flac_subframe_model", "vive_flac_subframe_model",
                        "--trust-foreign-module", shared / "lpc_math.vive",
                        "--trust-asm-module", shared / "lpc_rvv.vive"], stdout=sink, check=True)
    oracle = directory / "model-oracle"
    subprocess.run([*compiler, "-O3", "-fno-math-errno", "-fno-signed-zeros", "-I", shared, "-I", CORE / "runtime", HERE / "model_oracle.c", unit,
                    *link, "-o", oracle], check=True)
    subprocess.run([oracle], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="configured and built FFmpeg 8.1.1 stock tree")
    parser.add_argument("--native", type=Path, default=CORE / ".lake/build/bin/nativeC")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        compare(args.stock.resolve(), args.native.resolve(), Path(directory))
