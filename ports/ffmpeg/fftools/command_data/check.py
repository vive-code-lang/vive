"""Exercise metadata ownership and option diagnostics against the original command."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from qualify import compile_command


def check(stock, candidate, scratch):
    original = (stock / "src").resolve()
    for name, source, archives in (
        ("stock", original, []),
        ("checked", candidate / "source", sorted((candidate / "link").glob("libvive_*.a"))),
    ):
        obj = scratch / (name + ".o")
        command = compile_command(stock, "src/fftools/ffmpeg.c", "fftools/ffmpeg.o")
        command[1:1] = ['-DFFMPEG_COMMAND_SOURCE="' + str(source / "fftools/ffmpeg.c") + '"',
                        "-I" + str(candidate / "link"), "-I" + str(source), "-I" + str(original / "fftools")]
        for flag, value in [("-MF", obj.with_suffix(".d")), ("-MT", obj), ("-o", obj)]:
            command[command.index(flag) + 1] = value
        command[command.index("src/fftools/ffmpeg.c")] = Path(__file__).with_name("probe.c").resolve()
        subprocess.run(command, cwd=stock, check=True)
        link = compile_command(stock, "libavformat/libavformat.a", "ffmpeg_g")
        link[link.index("fftools/ffmpeg.o")] = obj
        last = max(i for i, arg in enumerate(link) if str(arg).startswith("fftools/") and str(arg).endswith(".o"))
        link[last + 1:last + 1] = archives
        exe = scratch / name
        link[link.index("-o") + 1] = exe
        subprocess.run(link, cwd=stock, check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    args = p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(args.stock.resolve(), args.candidate.resolve(), Path(tmp))
