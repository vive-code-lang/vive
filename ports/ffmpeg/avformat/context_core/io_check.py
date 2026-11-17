"""Compare the AVFormatContext URL, list, descriptor and I/O helpers with FFmpeg."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from avclient import client_link


def client(build, output, objects=(), seeded=False):
    command = client_link(build)
    source = (build / "src").resolve()
    flags = ["-std=c17", "-O2", "-I", build, "-I", source, "-I", source / "compat/stdbit"]
    if seeded:
        # Seed only the scratch bytes that upstream leaves unwritten. Keep
        # the actual decomposition, match, diagnostics and URL writes intact.
        original = source / "libavformat/avformat.c"
        body = original.read_text()
        begin = body.index("int ff_format_check_set_url(")
        end = body.index("int ff_format_io_close(", begin)
        unit = output.parent / "seeded-check-url.c"
        unit.write_text(
            '#include "libavutil/avassert.h"\n#include "libavutil/avstring.h"\n'
            '#include "libavutil/mem.h"\n#include "libavformat/avformat.h"\n'
            '#include "libavformat/url.h"\nstatic const char *previous;\n'
            'void format_io_seed(const char *s) { previous = s; }\n'
            'static size_t seeded_copy(char *dst, const char *src, size_t limit) {\n'
            '    if (!limit) strcpy(dst, previous);\n'
            '    return av_strlcpy(dst, src, limit);\n}\n'
            '#define av_strlcpy seeded_copy\n#define ff_format_check_set_url seeded_check_set_url\n'
            + body[begin:end])
        flags.extend(("-DFORMAT_IO_SEEDED", "-Dff_format_check_set_url=seeded_check_set_url", unit))
    index = command.index("ffprobe_g")
    command[index:index + 1] = [output, *flags, HERE / "io_probe.c", *objects]
    subprocess.run(command, cwd=build, check=True)
    return output


def check(stock, candidate, out, objects):
    out.mkdir(parents=True, exist_ok=True)
    reference = client(stock, out / "stock-io")
    checked = client(stock if objects else candidate, out / "surface-io", objects)
    old, new = (subprocess.check_output([exe]) for exe in (reference, checked))
    (out / "stock.trace").write_bytes(old)
    (out / "surface.trace").write_bytes(new)
    if old != new:
        raise ValueError(f"stock and Surface traces differ; see {out}")
    print(", ".join(f"{old.count(prefix)} {label}" for prefix, label in
                    ((b"codec ", "codec descriptors"), (b"unknown ", "unknown IDs"),
                     (b"list ", "allocation histories"), (b"url ", "URL changes"),
                     (b"close ", "close results"))))
    probe = client(stock, out / "seeded-original", seeded=True)
    stock_tcp = subprocess.check_output([probe, "tcp"])
    stock_udp = subprocess.check_output([probe, "udp"])
    zero = subprocess.check_output([probe, ""])
    fixed = subprocess.check_output([checked, "bare"])
    for name, trace in (("stock-prior-tcp", stock_tcp), ("stock-prior-udp", stock_udp),
                        ("stock-prior-empty", zero), ("surface-bare", fixed)):
        (out / (name + ".trace")).write_bytes(trace)
    if stock_tcp == stock_udp or b"bare-with-allow ret=0" not in stock_tcp or fixed != zero:
        raise ValueError("relative protocol was not isolated from stack contents")
    print("absent scheme uses the empty name; stock decisions followed each of two seeded prior names")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--object", type=Path, default=[], action="append")
    args = parser.parse_args()
    check(args.stock.resolve(), args.candidate.resolve(), args.out.resolve(),
          [path.resolve() for path in args.object])
