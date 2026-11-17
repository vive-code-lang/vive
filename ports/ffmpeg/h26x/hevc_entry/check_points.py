"""Compare HEVC entry-point syntax and corrected row spans with pinned FFmpeg."""
import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def check(stock, archive, cc):
    src = (stock / "src").resolve()
    source = (src / "libavcodec/hevc/hevcdec.c").read_text()
    header = source[source.index("    sh->num_entry_point_offsets = 0;"):
                    source.index("    if (pps->slice_header_extension_present_flag)")]
    wpp = source[source.index("static int hls_slice_data_wpp("):]
    spans = wpp[wpp.index("    offset = s->sh.data_offset;"):wpp.index("    s->data = data;")]
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp)
        (directory / "stock_points.inc").write_text(
            "static int stock_header(SliceHeader *sh, const HEVCContext *s, GetBitContext *gb, int enabled) {\n"
            "const HEVCPPS flags = { .tiles_enabled_flag = enabled }; const HEVCPPS *pps = &flags; int i;\n"
            + header + "return 0;\n}\n"
            "static int stock_offsets(HEVCContext *s, const H2645NAL *nal, int length) {\n"
            "int i, j; int64_t offset, startheader, cmpt;\n" + spans + "return 0;\n}\n")
        start = source.index("static int wpp_progress_init(")
        (directory / "stock_schedule.inc").write_text(source[start:source.index("static int set_side_data(", start)])
        for name in ("entry_points", "schedule_faults"):
            exe = directory / name
            subprocess.run([cc, "-std=c11", "-O2", "-I", directory, "-I", archive.parent, "-I", HERE,
                            "-I", stock, "-I", src, "-I", src / "libavcodec", HERE / (name + ".c"),
                            archive, stock / "libavutil/libavutil.a", "-lpthread", "-lm", "-o", exe], check=True)
            subprocess.run([exe], check=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock_build", type=Path)
    cli.add_argument("archive", type=Path)
    cli.add_argument("--cc", default="cc")
    args = cli.parse_args()
    check(args.stock_build.resolve(), args.archive.resolve(), args.cc)
