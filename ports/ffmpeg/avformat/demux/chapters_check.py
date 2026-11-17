"""Compare chapter end inference to the original private FFmpeg implementation."""
import argparse
from pathlib import Path
import shlex
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def compare_chapters(stock, link, out, cc="clang"):
    stock = Path(stock).resolve()
    source = (stock / "src").resolve()
    original = (source / "libavformat/demux.c").read_text()
    begin = original.index("static int chapter_start_cmp(")
    end = original.index("static int get_std_framerate(", begin)
    make = dict(line.split("=", 1) for line in (stock / "ffbuild/config.mak").read_text().splitlines()
                if "=" in line and not line.startswith("#"))
    outputs = []
    for name, implementation, libs in (
        ("stock", original[begin:end], []),
        ("vive", '#include "format_demux/chapters_host.h"\n', ["-L", link, "-lvive_format_demux"]),
    ):
        directory = Path(out) / name
        directory.mkdir(parents=True, exist_ok=True)
        (directory / "chapter_impl.h").write_text(implementation)
        exe = directory / "chapters"
        subprocess.run([cc, "-std=c17", "-O2", "-I", directory, "-I", stock, "-I", source,
                        "-I", link, HERE / "chapters_probe.c", *libs, stock / "libavutil/libavutil.a",
                        *shlex.split(make["EXTRALIBS-avutil"]), "-o", exe], check=True)
        outputs.append(subprocess.check_output([exe]).splitlines())
    if outputs[0] != outputs[1]:
        for a, b in zip(*outputs):
            if a != b:
                raise ValueError(f"chapter observation differs\nstock {a!r}\nVive {b!r}")
        raise ValueError("chapter observation count differs")
    return len(outputs[0])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--link", type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="vive-chapters-") as tmp:
        result = compare_chapters(args.stock, args.link.resolve(), tmp, args.cc)
    print(f"{result} complete chapter tables matched FFmpeg 8.1.1")
