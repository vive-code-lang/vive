"""Compare VLC-independent CABAC syntax and its adaptive state with the actual stock decoder."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[3] / "core"
PROCEDURES = ("avc_cabac_intra_type", "avc_cabac_intra4", "avc_cabac_chroma_mode")


def check(stock, library, cc, native, temp):
    # These procedures are inlined inside larger production workers. Export
    # the same checked bodies individually to observe each syntax boundary.
    source = HERE / "syntax.vive"
    pairs = [arg for name in PROCEDURES for arg in (name, "vive_" + name)]
    subprocess.run([native, "export-many", source, temp, *pairs, "--trust-foreign-module", source],
                   check=True)
    objects = []
    for name in PROCEDURES:
        unit = temp / ("vive_" + name + ".c")
        obj = unit.with_suffix(".o")
        subprocess.run([cc, "-std=c17", "-O2", "-fPIC", "-I", CORE / "runtime",
                        "-c", unit, "-o", obj], check=True)
        objects.append(str(obj))
    binary = temp / "syntax-check"
    subprocess.run(["make", "-s", "-f", "Makefile", "-f", HERE / "syntax_check.mk",
                    f"CHECK_SOURCE={HERE / 'syntax_check.c'}", f"CHECK_LIB={library}",
                    f"CHECK_OBJECTS={' '.join(objects)}", f"CHECK_BIN={binary}", binary],
                   cwd=stock, check=True)
    subprocess.run([binary], check=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path, help="configured stock FFmpeg build directory")
    cli.add_argument("library", type=Path, help="checked libvive_avc_cabac.a")
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    cli.add_argument("--native", type=Path, default=CORE / ".lake/build/bin/nativeC")
    args = cli.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(args.stock.resolve(), args.library.resolve(), args.cc, args.native, Path(tmp))
