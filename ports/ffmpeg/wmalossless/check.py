"""Compare registered Windows Media Audio Lossless decoding with a pinned stock FFmpeg."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
CORE = PORT.parents[1] / "core"
sys.path.insert(0, str(PORT))


def candidate(stock, out, native, cc):
    from wmalossless.build import library
    from upstream.native_probe import recipe, relink
    out.mkdir(exist_ok=True, parents=True)
    src = (stock / "src").resolve()
    rel = Path("libavcodec/wmalosslessdec.c")
    source = out / rel
    source.parent.mkdir(exist_ok=True)
    shutil.copyfile(src / rel, source)
    subprocess.run(["git", "apply", "--include=" + str(rel), HERE / "ffmpeg.patch"],
                   cwd=out, check=True)
    archive = library(out / "link", native, cc, CORE / "runtime")
    obj = out / "wmalosslessdec.o"
    command = recipe(stock, Path("src") / rel, str(rel.with_suffix(".o")))
    command[command.index("-o") + 1] = obj
    command[command.index("-MF") + 1] = obj.with_suffix(".d")
    command[-1] = source
    command[1:1] = ["-DCONFIG_LIBVIVE_WMA_LOSSLESS=1", "-I", out / "link",
                    "-I", src / rel.parent]
    subprocess.run(command, cwd=stock, check=True)
    exe = out / "ffmpeg"
    relink(stock, obj, exe, [archive])
    return exe


def streams(stock, checked, samples):
    import hashlib
    cases = (("lossless-wma","luckynight-partial.wma","s16le",209),
             ("lossless-wma24-1","master_audio_2.0_24bit.wma","s24le",0),
             ("lossless-wma24-2","Mega_Weird_Audio_Test_24bit.wma","s24le",0),
             ("lossless-wma24-rawtile","g2_24bit.wma","s24le",0))
    result = []
    for test, name, fmt, n in cases:
        for cpu in ("native", "0"):
            cpu_opt = [] if cpu == "native" else ["-cpuflags",cpu]
            opts = ["-frames:a",str(n)] if n else []
            args = ["-v","error",*cpu_opt,"-i",samples/"lossless-audio"/name,*opts,"-af","aresample","-f",fmt,"pipe:1"]
            ref, got = [subprocess.run([p,*args],capture_output=True,check=True).stdout for p in (stock/"ffmpeg",checked)]
            assert ref == got, (test,cpu,next((i for i,(a,b) in enumerate(zip(ref,got)) if a!=b),None))
            digest = hashlib.md5(got).hexdigest()
            assert digest == (stock/"src/tests/ref/fate"/test).read_text().strip(), test
            result.append((test,cpu,len(got),digest))
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path)
    cli.add_argument("out", type=Path)
    cli.add_argument("samples", type=Path)
    cli.add_argument("--native", type=Path, default=CORE / ".lake/build/bin/nativeC")
    cli.add_argument("--cc", default="clang")
    args = cli.parse_args()
    stock = args.stock.resolve()
    checked = candidate(stock, args.out.resolve(), args.native, args.cc)
    print(json.dumps(streams(stock, checked, args.samples.resolve())))
