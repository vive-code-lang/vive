"""Compare Snow row ownership, reconstructed coefficients, packets and decoded planes."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from filecmp import cmp
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from me_wavelet.check import pictures


def executable(build, archive, source, exe):
    subprocess.run(["make", "-s", "-f", "Makefile", "-f", HERE.parent / "h26x/service_check.mk",
                    f"CHECK_SOURCE={HERE / source}", f"CHECK_LIB={archive}",
                    f"CHECK_OUT={exe}", exe], cwd=build, check=True)
    return exe


def direct(build, archive, out):
    exe = executable(build, archive, "check.c", out.with_suffix(".check"))
    with out.open("wb") as trace:
        return subprocess.run([exe], stdout=trace, stderr=subprocess.PIPE, text=True,
                              check=True).stderr.strip()


def native_case(stock, candidate, folder, data, pred, quality, portable):
    cpu = ["-cpuflags", "0"] if portable else []
    enc = ["-nostdin", "-v", "error", *cpu, "-f", "rawvideo", "-pixel_format", "yuv420p",
           "-video_size", "80x48", "-framerate", "25", "-i", "pipe:0", "-threads", "1",
           "-c:v", "snow", "-strict", "-2", "-pred", str(pred), "-q:v", quality, "-g", "4",
           "-flags", "+mv4+qpel", "-fflags", "+bitexact", "-f", "nut", "pipe:1"]
    wire = [subprocess.check_output([ff, *enc], input=data) for ff in (stock, candidate)]
    if wire[0] != wire[1]:
        raise ValueError(f"Snow packets differ for {pred, quality, portable}")
    sample = folder / f"{pred}-{quality}-{portable}.nut"
    sample.write_bytes(wire[0])
    for path in (sample, "pipe:0"):
        dec = ["-nostdin", "-v", "error", *cpu, "-threads", "1", "-f", "nut", "-i", path,
               "-fps_mode", "passthrough", "-threads", "1", "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1"]
        raw = [subprocess.check_output([ff, *dec], input=wire[0] if path == "pipe:0" else None)
               for ff in (stock, candidate)]
        if raw[0] != raw[1] or len(raw[0]) != len(data):
            raise ValueError(f"Snow decoded planes differ for {pred, quality, portable, path}")
        if quality == ".001" and raw[0] != data:
            raise ValueError("lossless 5/3 failed to reconstruct the input")
    return len(wire[0])


def check(stock, candidate, archive):
    with TemporaryDirectory(prefix="ffmpeg-snow-inverse-") as temp, ThreadPoolExecutor() as pool:
        work = Path(temp)
        a, b = work / "stock.trace", work / "vive.trace"
        jobs = [pool.submit(direct, tree, archive, trace) for tree, trace in ((stock, a), (candidate, b))]
        summaries = [job.result() for job in jobs]
        if summaries[0] != summaries[1] or not cmp(a, b, shallow=False):
            raise ValueError("Snow row pool, inverse coefficients or DSP trace differs")
        print(f"{summaries[0]}, {a.stat().st_size} state and sample bytes matched", flush=True)
        config = set((stock / "config.h").read_text().splitlines())
        if {"#define ARCH_X86_64 1", "#define HAVE_INLINE_ASM 1"} <= config:
            subprocess.run([executable(stock, archive, "packed_check.c", work / "packed.check")], check=True)
        frames = 12
        data = pictures(80, 48, frames)
        cases = [(pred, quality, portable) for pred, quality in ((0, "4"), (1, "4"), (1, ".001"))
                 for portable in (False, True)]
        jobs = [pool.submit(native_case, stock / "ffmpeg", candidate / "ffmpeg", work, data, *case)
                for case in cases]
        sizes = [job.result() for job in jobs]
        print(f"{len(cases)} encodes matched in {sum(sizes)} bytes and "
              f"{len(cases) * frames * 2} decoded file/pipe frames")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("archive", type=Path)
    args = parser.parse_args()
    check(args.stock.resolve(), args.candidate.resolve(), args.archive.resolve())
