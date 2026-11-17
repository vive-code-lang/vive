"""Compare checked JPEG 2000 codeblock headers and payloads with pinned FFmpeg."""
import argparse
import os
from pathlib import Path
import subprocess
import textwrap

HERE = Path(__file__).resolve().parent
PACKETS = HERE.parent
CORE = PACKETS.parents[3] / "core"


def section(text, start, stop):
    begin = text.index(start)
    return textwrap.dedent(text[begin:text.index(stop, begin)])


def stock_functions(source):
    decoder = (source / "libavcodec/jpeg2000dec.c").read_text()
    bits = section(decoder, "static int get_bits(", "\nstatic void jpeg2000_flush")
    header = section(decoder, "                uint8_t bypass_term_threshold",
                     "            } else {\n                // This codeblock has no contribution")
    payload = section(decoder, "            if (!cblk->nb_terminationsinc && !cblk->lengthinc)",
                      "\n        }")
    # This check calls a single block directly, so skipping the outer block loop
    # completes that call. All segment parsing and payload statements are stock.
    payload = payload.replace("continue;", "return 0;", 1)
    return (bits.replace("get_bits(", "stock_bits(", 1) +
            "\nstatic int stock_segments(Jpeg2000DecoderContext *s, Jpeg2000Cblk *cblk, "
            "const Jpeg2000CodingStyle *codsty)\n{\nint newpasses, llen;\nvoid *tmp;\n" +
            header + "\nreturn 0;\n}\n"
            "static int stock_payload(Jpeg2000DecoderContext *s, Jpeg2000Cblk *cblk)\n"
            "{\nint cwsno;\n" + payload + "\nreturn 0;\n}\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="FFmpeg 8.1.1 release source")
    parser.add_argument("build", type=Path, help="configured stock FFmpeg with libavutil.a")
    parser.add_argument("out", type=Path)
    parser.add_argument("--core", type=Path, default=CORE)
    parser.add_argument("--native", type=Path, help="nativeC built for this host")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(exist_ok=True, parents=True)
    source, build = args.source.resolve(), args.build.resolve()
    native = args.native or args.core / ".lake/build/bin/nativeC"
    names = ("j2kp_segments", "j2kp_payload")
    module = PACKETS / "segments.vive"
    roots = [arg for name in names for arg in (name, "vive_" + name)]
    subprocess.run([native, "export-many", module, out, *roots,
                    "--trust-foreign-module", module], check=True)
    (out / "stock_segments.inc").write_text(stock_functions(source))
    exe = out / "segments-check"
    subprocess.run([args.cc, "-std=c11", "-g", "-O1", "-fsanitize=address,undefined",
                    "-fno-omit-frame-pointer", "-I", args.core / "runtime", "-I", PACKETS,
                    "-I", source, "-I", build, "-I", out, HERE / "segments.c",
                    *(out / ("vive_" + name + ".c") for name in names),
                    build / "libavutil/libavutil.a", "-lm", "-pthread", "-o", exe], check=True)
    subprocess.run([exe], check=True)


if __name__ == "__main__":
    main()
