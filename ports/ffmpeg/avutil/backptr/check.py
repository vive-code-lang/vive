"""Check the generated library, a writable split, and a normally muxed lossless AVI."""
import argparse
from pathlib import Path
import subprocess

from build import HERE, build


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("stock-build", "native-c", "out"):
        cli.add_argument("--" + name, type=Path, required=True)
    opts = cli.parse_args()
    out, stock, native = (p.resolve() for p in (opts.out, opts.stock_build, opts.native_c))
    out.mkdir(parents=True, exist_ok=True)
    core = native.parents[3]
    split = core / "bench/byte-windows/split-at.vive"
    units = []
    for source, entry, symbol in [(HERE / "backptr.vive", "av_backptr", "vive_av_backptr"),
                                  (split, "swap_adjacent", "vive_swap_adjacent"), (split, "swap_after", "vive_swap_after")]:
        path = out / (entry + ".c")
        with path.open("wb") as sink:
            subprocess.run([native, "export", source, entry, symbol], stdout=sink, check=True)
        units.append(path)
    avutil = stock / "libavutil/libavutil.a"
    for cc, flags in [("gcc", ["-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-no-pie"]),
                      ("clang", ["-O3", "-flto", "-fuse-ld=gold"])]:
        prog = out / ("direct-" + cc)
        subprocess.run([cc, "-std=c11", *flags, "-I", core / "runtime", *units, HERE / "check.c",
                        avutil, "-lm", "-pthread", "-o", prog], check=True)
        subprocess.run([prog], check=True)

    author = out / "author"
    libs = [stock / name / (name + ".a") for name in ("libavformat", "libavcodec", "libswresample", "libavutil")]
    subprocess.run(["cc", "-O2", "-I", stock, "-I", stock / "src", HERE / "media.c", *libs,
                    "-pthread", "-ldl", "-lz", "-lbz2", "-llzma", "-lm", "-o", author], check=True)
    clip, oracle = out / "normal.avi", out / "expected.bgr"
    subprocess.run([author, clip, oracle], check=True)
    observe = out / "observe.o"
    subprocess.run(["cc", "-O2", "-c", HERE / "observe.c", "-o", observe], check=True)
    build(out / "product", native, "clang", stock)
    build(out / "observed", native, "clang", stock, observe)
    for ffmpeg in (stock / "ffmpeg", out / "product/ffmpeg", out / "observed/ffmpeg"):
        p = subprocess.run([ffmpeg, "-v", "error", "-threads", "1", "-i", clip, "-pix_fmt", "bgr24",
                            "-f", "rawvideo", "-"], capture_output=True, check=True)
        assert p.stdout == oracle.read_bytes(), ffmpeg
        if ffmpeg.parent.name == "observed":
            assert b"48,48,48,48,192; bytes=48688" in p.stderr, p.stderr
    print("32 MSZH frames, 384 observed calls and all 49152 expected display bytes matched")


if __name__ == "__main__":
    main()
