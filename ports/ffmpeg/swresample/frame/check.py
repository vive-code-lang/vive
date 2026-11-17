"""Compare FFmpeg 8.1.1's public AVFrame API with the checked frame implementation."""
import argparse
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from swresample.frame.build import HERE, ROOTS, install


def compile_client(build, source, cc, executable, extra_objects=(), link=None):
    libs = []
    paths = ["-L" + str(link)] if link else []
    for line in (build / "ffbuild/config.mak").read_text().splitlines():
        if line.startswith("LDFLAGS="):
            paths.extend(flag for flag in shlex.split(line.partition("=")[2]) if flag.startswith("-L"))
        elif line.startswith(("EXTRALIBS-swresample=", "EXTRALIBS-avutil=")):
            libs.extend(shlex.split(line.partition("=")[2]))
    subprocess.run([cc, "-std=c11", "-O2", *paths, "-I", build, "-I", source, HERE / "client.c",
                    *extra_objects, build / "libswresample/libswresample.a", build / "libavutil/libavutil.a",
                    *libs, "-o", executable], check=True)


def compare(stock, native, runtime, cc, work, vive=None, link=None):
    src = (stock / "src").resolve()
    compile_client(stock, src, cc, work / "stock")
    if vive is None:
        # Reuse the stock libraries so any observed difference comes from the frame port.
        relative = Path("libswresample/swresample_frame.c")
        (work / relative).parent.mkdir()
        shutil.copyfile(src / relative, work / relative)
        subprocess.run(["git", "apply", HERE / "ffmpeg.patch"], cwd=work, check=True)
        adapter = work / "frame_adapter.o"
        subprocess.run([cc, "-std=c11", "-O2", "-DCONFIG_LIBVIVE_SWR=1",
                        "-I", stock, "-I", src, "-I", src / "libswresample", "-I", HERE.parent,
                        "-c", work / relative, "-o", adapter], check=True)
        compile_client(stock, src, cc, work / "vive",
                       [adapter, *install(work / "exports", native, runtime, cc)])
    else:
        calls = subprocess.check_output(["nm", "-u", vive / "libswresample/swresample_frame.o"], text=True)
        symbols = {line.split()[-1].removeprefix("_") for line in calls.splitlines() if line.split()}
        missing = {"vive_" + name for name in ROOTS} - symbols
        if missing:
            raise AssertionError(f"AVFrame object did not call {sorted(missing)}")
        compile_client(vive, vive / "src", cc, work / "vive", link=link)
    observations = []
    for name in ("stock", "vive"):
        pcm = work / (name + ".pcm")
        result = subprocess.run([work / name, pcm], capture_output=True)
        if result.returncode:
            raise RuntimeError(f"{name} exited {result.returncode}\n"
                               f"{result.stdout.decode()}{result.stderr.decode()}")
        (work / (name + ".calls")).write_bytes(result.stdout)
        observations.append((result.stdout, pcm.read_bytes()))
    stock_calls, stock_pcm = observations[0]
    vive_calls, vive_pcm = observations[1]
    if stock_calls != vive_calls:
        raise AssertionError((stock_calls.decode(), vive_calls.decode()))
    if stock_pcm != vive_pcm:
        first = next((i for i, (a, b) in enumerate(zip(stock_pcm, vive_pcm)) if a != b),
                     min(len(stock_pcm), len(vive_pcm)))
        raise AssertionError(f"PCM first differed at byte {first} of {len(stock_pcm)} stock/{len(vive_pcm)} checked")
    print(f"{len(stock_calls.splitlines())} public call observations matched, "
          f"{len(stock_pcm)} bytes of PCM matched")


if __name__ == "__main__":
    root = HERE.parents[3]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True, help="Configured stock FFmpeg build")
    parser.add_argument("--vive", type=Path, help="Configured Surface build; otherwise replace just the frame object")
    parser.add_argument("--link", type=Path, help="Vive archive directory for a complete Surface build")
    parser.add_argument("--native", type=Path, default=root / "core/.lake/build/bin/nativeC")
    parser.add_argument("--runtime", type=Path, default=root / "core/runtime")
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--out", type=Path, help="Parent directory for the temporary controls")
    a = parser.parse_args()
    with tempfile.TemporaryDirectory(dir=a.out) as temp:
        compare(a.stock.resolve(), a.native.resolve(), a.runtime.resolve(), a.cc, Path(temp),
                a.vive.resolve() if a.vive else None, a.link)
