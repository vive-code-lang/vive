"""Qualify the optional FFmpeg libsoxr engine against its registered stock implementation."""
import argparse
import os
from array import array
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from swresample.soxr.build import HERE, install


def compare(stock, native, runtime, cc, work):
    src = (stock / "src").resolve()
    config = (stock / "ffbuild/config.mak").read_text().splitlines()
    if "CONFIG_LIBSOXR=yes" not in config:
        raise ValueError("The stock FFmpeg build must enable libsoxr")
    flags = shlex.split(subprocess.check_output(["pkg-config", "--cflags", "soxr"], text=True))
    libs = shlex.split(subprocess.check_output(["pkg-config", "--libs", "soxr"], text=True))
    for line in config:
        if line.startswith(("EXTRALIBS-swresample=", "EXTRALIBS-avutil=")):
            libs.extend(shlex.split(line.partition("=")[2]))
    relative = Path("libswresample/soxr_resample.c")
    (work / relative).parent.mkdir()
    shutil.copyfile(src / relative, work / relative)
    subprocess.run(["git", "apply", HERE / "ffmpeg.patch"], cwd=work, check=True)
    include = ["-I", stock, "-I", src, "-I", src / "libswresample", "-I", HERE.parent]
    obj = work / "engine.o"
    subprocess.run([cc, "-std=c11", "-O2", "-DCONFIG_LIBVIVE_SWR=1", *include, *flags,
                    "-c", work / relative, "-o", obj], check=True)
    workers = install(work / "exports", native, runtime, cc)
    for name, objects in (("stock", ()), ("vive", (obj, *workers))):
        exe = work / name
        subprocess.run([cc, "-std=c11", "-O2", *include, HERE / "client.c", *objects,
                        stock / "libswresample/libswresample.a", stock / "libavutil/libavutil.a",
                        *libs, "-o", exe], check=True)
    status_rows = exact_bytes = dither_samples = max_delta = 0
    for mode in range(4):
        records = []
        for name in ("stock", "vive"):
            pcm, randomized = work / f"{name}.pcm", work / f"{name}.s16"
            result = subprocess.run([work / name, pcm, randomized], capture_output=True,
                                    env={**os.environ, "VIVE_SWR_TEST_ROUND": str(mode)})
            if result.returncode:
                raise RuntimeError(f"{name} exited {result.returncode} in mode {mode}\n"
                                   f"{result.stdout.decode()}{result.stderr.decode()}")
            records.append((result.stdout, pcm.read_bytes(), array("h", randomized.read_bytes())))
        expected, got = records
        if expected[0] != got[0]:
            raise AssertionError(f"return counts, output bounds or delays differed in mode {mode}")
        if expected[1] != got[1]:
            raise AssertionError(f"float, double or signed 32-bit PCM differed in mode {mode}")
        # libsoxr seeds its triangular S16 dither separately for each engine.
        distance = max(abs(x - y) for x, y in zip(expected[2], got[2], strict=True))
        if distance > 2:
            raise AssertionError(f"S16 output differed by {distance} in mode {mode}")
        max_delta = max(distance, max_delta)
        status_rows += len(got[0].splitlines())
        exact_bytes += len(got[1])
        dither_samples += len(got[2])
    queued = []
    for target, window in (("stock", 1024), ("vive", 349)):
        pcm = work / f"queue-{target}.pcm"
        subprocess.run([work / target, pcm, work / f"unused-{target}", str(window)],
                       stdout=subprocess.DEVNULL, check=True)
        queued.append(pcm.read_bytes())
    if queued[0] != queued[1]:
        raise AssertionError("queued-input EOF changed the resampled PCM")
    holds = []
    for target, mode in (("stock", "roomy"), ("vive", "hold")):
        pcm = work / f"first-{target}.pcm"
        subprocess.run([work / target, pcm, work / f"unused-{target}", mode],
                       stdout=subprocess.DEVNULL, check=True)
        holds.append(pcm.read_bytes())
    if holds[0] != holds[1]:
        raise AssertionError("initial zero-output buffering changed PCM")
    print(f"four FP rounding modes, {status_rows} matching status and clock rows, "
          f"{exact_bytes} matching deterministic PCM bytes, "
          f"{dither_samples} S16 samples, largest dither difference {max_delta}; "
          f"{len(queued[1])} queued-input and {len(holds[1])} zero-output-buffer PCM bytes "
          "matched stock runs with room for the output")


if __name__ == "__main__":
    root = HERE.parents[3]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True, help="FFmpeg build configured with --enable-libsoxr")
    parser.add_argument("--native", type=Path, default=root / "core/.lake/build/bin/nativeC")
    parser.add_argument("--runtime", type=Path, default=root / "core/runtime")
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--out", type=Path, help="Parent directory for the temporary controls")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(dir=args.out) as temp:
        compare(args.stock.resolve(), args.native.resolve(), args.runtime.resolve(), args.cc, Path(temp))
