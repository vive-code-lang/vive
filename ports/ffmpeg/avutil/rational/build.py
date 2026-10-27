"""Build the checked public rational API into the pinned FFmpeg tools."""
import argparse
import os
from pathlib import Path
import shlex
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
MODULES = {"reduce.vive": ("av_reduce",), "rational.vive": ("av_mul_q", "av_div_q", "av_add_q", "av_sub_q")}


def library(out, native, cc, runtime=None, source=None, flags=()):
    runtime = runtime or native.resolve().parents[3] / "runtime"
    source = source or HERE
    out.mkdir(parents=True, exist_ok=True)
    for header in ("rational_vive.h", "vive_rational.h"):
        shutil.copyfile(HERE / header, out / header)
    objects = []
    for module, names in MODULES.items():
        for name in names:
            generated = out / (name + ".c")
            with generated.open('wb') as sink:
                subprocess.run([native, "export", source / module, name, "vive_" + name], stdout=sink, check=True)
            obj = out / (name + ".o")
            subprocess.run([cc, "-std=c11", "-O2", "-fPIC", "-I", runtime, *flags,
                            "-c", generated, "-o", obj], check=True)
            objects.append(obj)
    archive = out / "libvive_rational.a"
    subprocess.run(["ar", "rcs", archive, *objects], check=True)
    return archive


def recipe(build, source, target, needle):
    lines = subprocess.check_output(["make", "-snW", source, "V=1", target], cwd=build, text=True).splitlines()
    command, = [shlex.split(line) for line in lines if needle in line]
    return command


def relink(stock, out, native, cc, sanitize=False, mutant=False):
    version = subprocess.check_output([stock / 'ffmpeg', '-version'], text=True).splitlines()[0]
    if not version.startswith('ffmpeg version 8.1.1 '):
        raise ValueError(version)
    out.mkdir(parents=True, exist_ok=True)
    upstream = (stock / "src").resolve()
    source = HERE
    if mutant:
        source = out / "mutant"
        source.mkdir(exist_ok=True)
        shutil.copyfile(HERE / "rational.vive", source / "rational.vive")
        original = (HERE / "reduce.vive").read_text()
        old = '  set rn n\n  set rd d'
        new = '''  set rn n
  eq n 30000 -> watch_rate publish
watch_rate:
  eq d 1001 -> drift publish
drift:
  add rn rn 1
publish:
  set rd d'''
        if original.count(old) != 1:
            raise ValueError("cannot find the exact reduction")
        (source / "reduce.vive").write_text(original.replace(old, new))
    san = ['-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer'] if sanitize else []
    archive = library(out, native, cc, source=source, flags=san)
    donor = upstream / "libavutil/rational.c"
    overlay = out / "src"
    changed = overlay / "libavutil/rational.c"
    changed.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(donor, changed)
    subprocess.run(["git", "apply", "--include=libavutil/rational.c", HERE / "ffmpeg.patch"],
                   cwd=overlay, env={**os.environ, "GIT_CEILING_DIRECTORIES": str(out)}, check=True)
    (out / "config.h").write_text((stock / "config.h").read_text() + "\n#define CONFIG_LIBVIVE_RATIONAL 1\n")
    build = recipe(stock, str(donor), "libavutil/rational.o", " -o libavutil/rational.o ")
    obj = out / "rational.o"
    for i, arg in enumerate(build):
        if arg.endswith("/rational.c"):
            build[i] = changed
        elif arg.endswith("/rational.d"):
            build[i] = out / "rational.d"
    build[build.index("-o") + 1] = obj
    build[1:1] = ["-I", out, "-I", upstream / "libavutil"]
    subprocess.run([*build, *san], cwd=stock, check=True)
    lib = out / "libavutil.a"
    shutil.copyfile(stock / "libavutil/libavutil.a", lib)
    subprocess.run(["ar", "rcs", lib, obj], check=True)
    for tool in ('ffmpeg', 'ffprobe'):
        target = tool + '_g'
        link = recipe(stock, 'libavutil/libavutil.a', target, f' -o {target} ')
        link[link.index(target)] = out / tool
        link[link.index('-lavutil')] = lib
        subprocess.run([*link, archive, *san], cwd=stock, check=True)
    return archive


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--stock-build', required=True, type=Path)
    cli.add_argument('--out', required=True, type=Path)
    cli.add_argument('--native-c', required=True, type=Path)
    cli.add_argument('--cc', default=os.environ.get("CC", "cc"))
    cli.add_argument('--sanitize', action='store_true')
    cli.add_argument('--mutate-rate', action='store_true')
    args = cli.parse_args()
    print(relink(args.stock_build.resolve(), args.out.resolve(), args.native_c.resolve(), args.cc,
                 args.sanitize, args.mutate_rate))
