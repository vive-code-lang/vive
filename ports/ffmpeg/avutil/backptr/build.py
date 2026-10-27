"""Build the Vive backpointer library and optionally install it in a pinned FFmpeg CLI."""
import argparse
import os
from pathlib import Path
import shlex
import shutil
import subprocess

HERE = Path(__file__).resolve().parent


def recipe(stock, source, target):
    lines = subprocess.check_output(["make", "-snW", str(source), "V=1", target], cwd=stock, text=True)
    command, = (shlex.split(line) for line in lines.splitlines() if f" -o {target} " in line)
    return command


def build(out, native, cc, stock=None, observer=None):
    out.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "vive_backptr.h", out / "vive_backptr.h")
    unit = out / "backptr.c"
    with unit.open("wb") as sink:
        subprocess.run([native, "export", HERE / "backptr.vive", "av_backptr", "vive_av_backptr"], stdout=sink, check=True)
    obj = out / "backptr.o"
    runtime = native.resolve().parents[3] / "runtime"
    subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", runtime, "-c", unit, "-o", obj], check=True)
    archive = out / "libvive_backptr.a"
    subprocess.run(["ar", "rcs", archive, obj], check=True)
    if stock is None:
        return

    upstream = (stock / "src").resolve()
    donor = upstream / "libavutil/mem.c"
    overlay = out / "src"
    changed = overlay / "libavutil/mem.c"
    changed.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(donor, changed)
    subprocess.run(["git", "apply", "--include=libavutil/mem.c", HERE / "ffmpeg.patch"],
                   cwd=overlay, env={**os.environ, "GIT_CEILING_DIRECTORIES": str(out)}, check=True)
    (out / "config.h").write_text((stock / "config.h").read_text() + "\n#define CONFIG_LIBVIVE_BACKPTR 1\n")
    command = recipe(stock, donor, "libavutil/mem.o")
    mem = out / "mem.o"
    command[command.index("-o") + 1] = mem
    for i, arg in enumerate(command):
        if str(arg).endswith("/mem.c"):
            command[i] = changed
        elif str(arg).endswith("/mem.d"):
            command[i] = out / "mem.d"
    command[1:1] = ["-I", out, "-I", upstream / "libavutil"]
    subprocess.run(command, cwd=stock, check=True)
    avutil = out / "libavutil.a"
    shutil.copyfile(stock / "libavutil/libavutil.a", avutil)
    subprocess.run(["ar", "rcs", avutil, mem], check=True)
    command = recipe(stock, "libavutil/libavutil.a", "ffmpeg_g")
    command[command.index("-o") + 1] = out / "ffmpeg"
    command[command.index("-lavutil")] = avutil
    if observer:
        command.extend(["-Wl,--wrap=vive_av_backptr", str(observer)])
    subprocess.run([*command, archive], cwd=stock, check=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--native-c", type=Path, required=True)
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--cc", default="cc")
    cli.add_argument("--stock-build", type=Path)
    cli.add_argument("--observer", type=Path)
    opts = cli.parse_args()
    build(opts.out.resolve(), opts.native_c.resolve(), opts.cc,
          opts.stock_build.resolve() if opts.stock_build else None,
          opts.observer.resolve() if opts.observer else None)
