"""Build the checked public rational API into the pinned FFmpeg tools."""
import argparse
import os
from pathlib import Path
import shlex
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
MODULES = {
    "reduce.vive": ("av_reduce", "av_gcd_q"),
    "float.vive": ("av_d2q", "av_q2intfloat"),
    "nearest.vive": ("av_nearer_q", "av_find_nearest_q_idx"),
    "rational.vive": ("av_mul_q", "av_div_q", "av_add_q", "av_sub_q"),
}


CONTROLS = {
    'rate': ("reduce.vive", "  set rn n\n  set rd d", '''  set rn n
  eq n 30000 -> watch_rate publish
watch_rate:
  eq d 1001 -> drift publish
drift:
  add rn rn 1
publish:
  set rd d'''),
    'float': ("float.vive", "fp.mul product value scale", "fp.add product value scale"),
    'binary32': ("float.vive", "fp.bits out sample", "fp.bits out sample\n  xor out out 1"),
    'nearest': ("nearest.vive", "set index choice", "set index 0"),
    'gcd': ("reduce.vive", "call rat_gcd an bn n ?\n  set d lcm",
            "call rat_gcd an bn n ?\n  add n n 1\n  set d lcm"),
}


def library(out, native, cc, runtime=None, source=None, flags=(), ieee_native=None):
    runtime = runtime or native.resolve().parents[3] / "runtime"
    out.mkdir(parents=True, exist_ok=True)
    for header in ("rational_vive.h", "vive_rational.h"):
        shutil.copyfile(HERE / header, out / header)
    objects = []
    for module, names in MODULES.items():
        compiler = ieee_native if module == "float.vive" and ieee_native else native
        ieee = ["-fno-fast-math", "-frounding-math", "-ffp-contract=off"] if module == "float.vive" else []
        headers = compiler.resolve().parents[3] / "runtime" if compiler != native else runtime
        directory = source or HERE
        for name in names:
            generated = out / (name + ".c")
            with generated.open('wb') as sink:
                subprocess.run([compiler, "export", directory / module, name, "vive_" + name], stdout=sink, check=True)
            obj = out / (name + ".o")
            subprocess.run([cc, "-std=c11", "-O2", "-fPIC", "-I", headers, *ieee, *flags,
                            "-c", generated, "-o", obj], check=True)
            objects.append(obj)
    archive = out / "libvive_rational.a"
    subprocess.run(["ar", "rcs", archive, *objects], check=True)
    return archive


def recipe(build, source, target, needle):
    lines = subprocess.check_output(["make", "-snW", source, "V=1", target], cwd=build, text=True).splitlines()
    command, = [shlex.split(line) for line in lines if needle in line]
    return command


def relink(stock, out, native, cc, sanitize=False, mutation=None, ieee_native=None):
    version = subprocess.check_output([stock / 'ffmpeg', '-version'], text=True).splitlines()[0]
    if not version.startswith('ffmpeg version 8.1.1 '):
        raise ValueError(version)
    out.mkdir(parents=True, exist_ok=True)
    upstream = (stock / "src").resolve()
    source = None
    if mutation:
        source = out / "mutant/avutil/rational"
        source.mkdir(parents=True, exist_ok=True)
        for name in MODULES:
            shutil.copyfile(HERE / name, source / name)
        time = source.parent / "time"
        time.mkdir(exist_ok=True)
        shutil.copyfile(HERE.parent / "time/time.vive", time / "time.vive")
        module, old, new = CONTROLS[mutation]
        target = source / module
        text = target.read_text()
        if text.count(old) != 1:
            raise ValueError(f"cannot find mutation input: {old}")
        target.write_text(text.replace(old, new))
    san = ['-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer'] if sanitize else []
    archive = library(out, native, cc, source=source, flags=san, ieee_native=ieee_native)
    donor = upstream / "libavutil/rational.c"
    overlay = out / "src"
    changed = overlay / "libavutil/rational.c"
    changed.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(donor, changed)
    subprocess.run(["git", "apply", "--include=libavutil/rational.c", HERE / "ffmpeg.patch"],
                   cwd=overlay, env={**os.environ, "GIT_CEILING_DIRECTORIES": str(out)}, check=True)
    (out / "config.h").write_text((stock / "config.h").read_text() + "\n#define CONFIG_LIBVIVE_RATIONAL 1\n")
    make_config = (stock / "ffbuild/config.mak").read_text().splitlines()
    source_path = next(line.removeprefix("SRC_PATH=") for line in make_config if line.startswith("SRC_PATH="))
    build = recipe(stock, str(Path(source_path) / "libavutil/rational.c"),
                   "libavutil/rational.o", " -o libavutil/rational.o ")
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
    cli.add_argument('--ieee-native-c', type=Path, help='separate checked binary64 compiler and matching runtime')
    cli.add_argument('--sanitize', action='store_true')
    mutations = cli.add_mutually_exclusive_group()
    for name in CONTROLS:
        mutations.add_argument('--mutate-' + name, dest='mutation', action='store_const', const=name)
    args = cli.parse_args()
    print(relink(args.stock_build.resolve(), args.out.resolve(), args.native_c.resolve(), args.cc,
                 args.sanitize, args.mutation, args.ieee_native_c))
