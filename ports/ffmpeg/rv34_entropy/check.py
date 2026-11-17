"""Compare RealVideo codebook construction and block decoding with FFmpeg."""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
TABLES = ("static av_cold void rv34_gen_vlc_ext(", "static av_cold void rv34_gen_vlc(",
          "static av_cold void rv34_init_tables(")
OPS = ("static int rv34_decode_cbp(", "static inline void decode_coeff(",
       "static inline void decode_subblock(", "static inline void decode_subblock1(",
       "static inline void decode_subblock3(", "static int rv34_decode_block(",
       "static inline RV34VLC* choose_vlc_set(")


def functions(text, heads):
    selected = []
    for head in heads:
        start = text.index(head)
        end = text.index("{", start) + 1
        depth = 1
        while depth:
            depth += (text[end] == "{") - (text[end] == "}")
            end += 1
        selected.append(text[start:end])
    return "\n\n".join(selected)


def check(stock, link, cc):
    src = (stock / "src").resolve()
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        unit = Path("libavcodec/rv34.c")
        (d / unit).parent.mkdir()
        shutil.copyfile(src / unit, d / unit)
        (d / "stock_entropy.h").write_text(functions((d / unit).read_text(), TABLES + OPS))
        subprocess.run(["git", "apply", "--include=" + str(unit), HERE / "ffmpeg.patch"], cwd=d, check=True)
        (d / "checked_tables.h").write_text(functions((d / unit).read_text(), TABLES[1:]))
        for cached in (0, 1):
            for unchecked in (0, 1):
                exe = d / "check"
                subprocess.run([cc, "-O2", f"-DCACHED_BITSTREAM_READER={cached}",
                                f"-DUNCHECKED_BITSTREAM_READER={unchecked}", "-I", stock, "-I", src,
                                "-I", src / "libavcodec", "-I", d, "-I", link, HERE / "check.c",
                                link / "libvive_rv34_entropy.a", stock / "libavcodec/libavcodec.a",
                                stock / "libavutil/libavutil.a", "-lm", "-o", exe], check=True)
                subprocess.run([exe], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("link", type=Path)
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    check(args.stock.resolve(), args.link.resolve(), args.cc)
