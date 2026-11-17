"""Compare frame ownership after each FFmpeg allocation fails, including alpha buffer replacement."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile


def check(stock, checked, cc):
    tests = Path(__file__).resolve().parent
    source = stock / "src"
    code = (source / "libavcodec/hevc/refs.c").read_text()
    allocate = code[code.index("static int replace_alpha_plane("):
                    code.index("static void unref_missing_refs(")]
    missing = code[code.index("static HEVCFrame *generate_missing_ref("):
                   code.index("/* add a reference with the given poc")]
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp)
        (directory / "stock_alloc.inc").write_text(allocate + missing)
        client = directory / "alloc-faults"
        subprocess.run([cc, "-O2", "-std=c17", "-I", directory, "-I", tests.parent,
                        "-I", stock, "-I", source, tests / "alloc_faults.c",
                        checked.parent / "link/libvive_hevc_refs.a",
                        stock / "libavutil/libavutil.a", "-o", client], check=True)
        subprocess.run([client], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="Configured stock FFmpeg build")
    parser.add_argument("checked", type=Path, help="Configured Surface FFmpeg build")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = parser.parse_args()
    check(args.stock.resolve(), args.checked.resolve(), args.cc)
