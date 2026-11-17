"""Compare LMCS table derivation and registered luma filters with stock FFmpeg."""
import argparse
import re
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    stock = args.stock.resolve()
    src = (stock / "src").resolve()
    text = (src / "libavcodec/vvc/ps.c").read_text()
    start = text.index("static av_always_inline uint16_t lmcs_derive_lut_sample(")
    end = text.index("\n}", text.index("static int lmcs_derive_lut(", start)) + 2
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "stock_lmcs.inc").write_text(text[start:end] + "\n")
        template = (src / "libavcodec/vvc/intra_template.c").read_text()
        start = template.index("static int FUNC(lmcs_sum_samples)")
        end = template.index("static av_always_inline void FUNC(ref_filter)", start)
        body = template[start:end]
        parts = []
        for depth in (8, 10, 12):
            variant = re.sub(r"FUNC\((\w+)\)", lambda m: "stock_" + m.group(1) + "_" + str(depth), body)
            variant = variant.replace("stock_lmcs_scale_chroma_", "stock_scale_")
            variant = re.sub(r"\bpixel\b", "uint8_t" if depth == 8 else "uint16_t", variant.replace("BIT_DEPTH", str(depth)))
            parts.append(variant)
        (work / "stock_chroma.inc").write_text("\n".join(parts))
        for name in ("check", "check_chroma"):
            exe = work / name
            subprocess.run([args.cc, "-O2", "-I", work, "-I", HERE, "-I", stock, "-I", src, "-I", src / "libavcodec",
                            HERE / (name + ".c"), args.archive, stock / "libavcodec/libavcodec.a",
                            stock / "libavutil/libavutil.a", "-lm", "-lz", "-pthread", "-o", exe], check=True)
            subprocess.run([exe], check=True)


if __name__ == "__main__":
    main()
