"""Compare the installed MPVUnquantDSPContext callbacks and scan tables byte for byte."""
import argparse
from pathlib import Path
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def exercise(build, output, cc):
    source = (build / "src").resolve()
    config = dict(s.split("=", 1) for s in (build / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in s)
    libs = [build / name / (name + ".a") for name in ("libavcodec", "libavutil")]
    flags = shlex.split(" ".join(config[k] for k in ("LDFLAGS", "EXTRALIBS-avcodec", "EXTRALIBS-avutil")))
    subprocess.run([cc, "-std=c11", "-O2", "-I", build, "-I", source,
                    HERE / "check.c", *libs, *flags, "-o", output], check=True)
    return subprocess.check_output([output])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        ref = exercise(args.stock.resolve(), Path(temp) / "ref", args.cc)
        out = exercise(args.candidate.resolve(), Path(temp) / "out", args.cc)
        if ref != out:
            offset = next(i for i, (a, b) in enumerate(zip(ref, out)) if a != b)
            raise SystemExit(f"first difference at byte {offset}, coefficient block {(offset - 128) // 128}")
        print(f"Both scan arrays and {(len(ref) - 128) // 128} inverse-quantized coefficient blocks matched")
