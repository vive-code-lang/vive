"""Compare the registered FFV1 headers and quantizer with FFmpeg's stock entry points."""
import argparse
from pathlib import Path
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
RANGE = ("ff_init_range_encoder", "ff_init_range_decoder", "ff_build_rac_states", "ff_rac_terminate")
PARSERS = ("ff_ffv1_get_symbol", "ff_ffv1_read_extra_header", "ff_ffv1_parse_header",
           "ff_ffv1_read_quant_tables")


def run(build, out, cc, output):
    source, target, link = build / "src-stock", build / "vive", build / "link"
    codec = source / "libavcodec"
    out.mkdir(parents=True, exist_ok=True)
    encoder = (codec / "ffv1enc.c").read_text()
    writers = encoder[encoder.index("static av_always_inline av_flatten void put_symbol_inline"):
                      encoder.index("static inline void put_vlc_symbol")]
    (out / "stock_writer.h").write_text(writers)

    def names(symbols):
        return "".join(f"#define {name} stock_{name}\n" for name in symbols)

    (out / "stock_range.c").write_text(names(RANGE) + '#include "libavcodec/rangecoder.c"\n')
    original = (codec / "ffv1.c").read_text()
    start = original.index("int ff_ffv1_get_symbol(")
    symbol = original[start:original.index("\n}", start) + 2]
    (out / "stock_parser.c").write_text(names(RANGE + PARSERS) + '#include "libavcodec/ffv1_parse.c"\n' + symbol + "\n")

    flags = [*shlex.split(cc), "-O2", "-std=c11", "-D_DARWIN_C_SOURCE", "-D_POSIX_C_SOURCE=200809L",
             "-DHAVE_AV_CONFIG_H", "-I", str(out), "-I", str(target), "-I", str(source)]
    triple = subprocess.check_output([*shlex.split(cc), "-dumpmachine"], text=True)
    dead = "-Wl,-dead_strip" if "darwin" in triple else "-Wl,--gc-sections"
    libs = [target / "libavcodec/libavcodec.a", link / "libvive_ffv1_syntax.a", link / "libvive_range_coder.a",
            target / "libavutil/libavutil.a", "-lm", "-pthread", dead]
    executable = output or out / "check"
    subprocess.run([*flags, out / "stock_range.c", out / "stock_parser.c", HERE / "check.c",
                    HERE / "format_check.c", *libs, "-o", executable], check=True)
    if not output:
        subprocess.run([executable], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, help="registered build containing vive/, src-stock/ and link/")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--output", type=Path, help="save the executable for a cross target")
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    if args.out:
        run(args.build.resolve(), args.out.resolve(), args.cc, args.output)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            run(args.build.resolve(), Path(tmp), args.cc, args.output)
