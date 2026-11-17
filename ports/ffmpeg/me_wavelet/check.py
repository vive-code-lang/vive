"""Compare forward subbands, registered motion scores, encoded packets and decoded planes."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def pictures(width, height, count):
    return bytes(
        ((x - 3 * t) * 5 ^ (y + t) * 7 ^ ((x // 12 + y // 9 + t // 2) & 1) * 81 ^ 19 * plane) & 255
        for t in range(count)
        for plane in range(3)
        for y in range(height >> bool(plane))
        for x in range(width >> bool(plane))
    )


def encode_decode(ffmpeg, data, codec, metric, prediction, cpu):
    fmt = "nut" if codec == "snow" else "m4v"
    common = [ffmpeg, "-nostdin", "-v", "error", *cpu]
    options = ["-motion_est", "iter", "-pred", str(prediction)] if codec == "snow" else ["-bf", "1", "-flags", "+mv4"]
    encode = [*common, "-f", "rawvideo", "-pixel_format", "yuv420p", "-video_size", "80x48",
              "-framerate", "25", "-i", "pipe:0", "-threads", "1", "-c:v", codec, "-strict", "-2",
              "-q:v", "4", "-g", "7", "-cmp", str(metric), "-subcmp", str(metric),
              "-mbcmp", str(metric), *options, "-fflags", "+bitexact", "-f", fmt, "pipe:1"]
    wire = subprocess.check_output(encode, input=data)
    decode = [*common, "-threads", "1", "-f", fmt, "-i", "pipe:0", "-fps_mode", "passthrough",
              "-c:v", "rawvideo", "-threads", "1", "-f", "framecrc", "pipe:1"]
    return wire, subprocess.check_output(decode, input=wire)


def check(stock, candidate, archive):
    with TemporaryDirectory(prefix="ffmpeg-snow-wavelet-") as tmp:
        probe = Path(tmp) / "wavelet-check"
        subprocess.run(["make", "-s", "-f", "Makefile", "-f", HERE.parent / "h26x/service_check.mk",
                        f"CHECK_SOURCE={HERE / 'check.c'}", f"CHECK_LIB={archive}",
                        f"CHECK_OUT={probe}", probe], cwd=stock, check=True)
        subprocess.run([probe], check=True)
    count = 10
    data = pictures(80, 48, count)
    cases = [(codec, metric, pred, cpu) for codec in ("mpeg4", "snow") for metric in (11, 12)
             for pred in ((0, 1) if codec == "snow" else (0,))
             for cpu in ((), ("-cpuflags", "0"))]

    def compare(case):
        a = encode_decode(stock / "ffmpeg", data, *case)
        b = encode_decode(candidate / "ffmpeg", data, *case)
        if a != b or not a[0]:
            raise ValueError(f"encoded packets or decoded planes differ for {case}")
        frames = sum(bool(line) and not line.startswith(b"#") for line in a[1].splitlines())
        if frames != count:
            raise ValueError(f"expected {count} frames for {case}, decoded {frames}")
        return len(a[0]), frames

    with ThreadPoolExecutor() as pool:
        sizes = list(pool.map(compare, cases))
    print(f"{len(sizes)} MPEG-4 and Snow encodes matched in {sum(b for b, _ in sizes)} bytes "
          f"and {sum(f for _, f in sizes)} decoded frames")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("archive", type=Path)
    args = parser.parse_args()
    check(args.stock.resolve(), args.candidate.resolve(), args.archive.resolve())
