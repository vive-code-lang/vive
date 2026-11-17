"""Compare each HEVC picture allocation and rollback against the pinned implementation."""
import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def check(stock, library, cc):
    source = (stock / "src").resolve()
    text = (source / "libavcodec/hevc/hevcdec.c").read_text()
    arrays = text[text.index("static void pic_arrays_free("):text.index("static int pred_weight_table(")]
    start = text.index("static int set_sps(")
    activate = text[start:text.index("static int hls_slice_header(", start)]
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp)
        (tmp / "stock_arrays.inc").write_text(arrays + activate)
        exe = tmp / "faults"
        subprocess.run([cc, "-std=c11", "-O2", "-I", tmp, "-I", HERE, "-I", library.parent,
                        "-I", stock, "-I", source, "-I", source / "libavcodec",
                        HERE / "faults.c", library, "-o", exe], check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("library", type=Path)
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    check(args.stock.resolve(), args.library.resolve(), args.cc)
