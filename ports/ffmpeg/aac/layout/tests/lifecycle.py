"""Compare decoder startup and cleanup, including every failed MDCT allocation, to pinned FFmpeg."""
import argparse
from pathlib import Path
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("link", type=Path)
    parser.add_argument("--sanitizers", action="store_true")
    args = parser.parse_args()
    stock = args.stock.resolve()
    src = stock / "src"
    original = (src / "libavcodec/aac/aacdec.c").read_text()
    begin = original.index("static av_cold void flush(")
    before_default = original.index("/**\n * Set up channel positions", begin)
    close = original.index("static av_cold int decode_close(")
    end = original.index("/**\n * Skip data_stream_element;", close)
    original = (original[begin:before_default] + original[close:end]).replace(
        "void flush(", "void stock_flush(").replace("int decode_close(", "int stock_close(").replace(
        "int ff_aac_decode_init(", "int stock_init(")
    config = dict(line.split("=", 1) for line in (stock / "ffbuild/config.mak").read_text().splitlines() if "=" in line)
    cc = shlex.split(config["CC"])
    with tempfile.TemporaryDirectory() as output:
        out = Path(output)
        (out / "original.inc").write_text(original)
        command = [*cc, "-std=c17", "-O1", "-DHAVE_AV_CONFIG_H", "-I", stock, "-I", src,
                   "-I", src / "libavcodec/aac", "-I", args.link.resolve(), "-I", HERE.parent,
                   "-I", out]
        if args.sanitizers:
            command += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"]
        libraries = [stock / "libavcodec/libavcodec.a", stock / "libavutil/libavutil.a"]
        for key in ("EXTRALIBS-avcodec", "EXTRALIBS-avutil"):
            libraries.extend(shlex.split(config.get(key, "")))
        subprocess.run([*command, HERE / "lifecycle_client.c", args.link.resolve() / "libvive_aac_layout.a",
                        *libraries, "-o", out / "lifecycle"], check=True)
        subprocess.run([out / "lifecycle"], check=True)


if __name__ == "__main__":
    main()
