"""Compare registered metric selection, scores and MPEG encoder packets against a stock build."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from itertools import zip_longest
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def probe(build, output):
    subprocess.run(["make", "-s", "-f", "Makefile", "-f", HERE.parent / "h26x/service_check.mk",
                    f"CHECK_SOURCE={HERE / 'check.c'}", f"CHECK_LIB={build / 'libavcodec/libavcodec.a'}",
                    f"CHECK_OUT={output}", output], cwd=build, check=True)
    return subprocess.check_output([output]).splitlines()


def pictures(width=64, height=48, frames=16):
    out = bytearray()
    for frame in range(frames):
        for plane in range(3):
            w, h = (width, height) if plane == 0 else (width // 2, height // 2)
            for y in range(h):
                for x in range(w):
                    out.append(((x + 3 * frame) * (7 + plane) ^ ((y - frame) * 17) ^
                                ((x // 8 + y // 5 + frame) & 1) * 113) & 255)
    return bytes(out)


def encode(ffmpeg, codec, metric, exact, data):
    fmt = {"mpeg1video": "mpeg1video", "mpeg2video": "mpeg2video", "mpeg4": "m4v"}[codec]
    args = ["-nostdin", "-v", "error", "-f", "rawvideo", "-pixel_format", "yuv420p", "-video_size",
            "64x48", "-framerate", "25", "-i", "pipe:0", "-an", "-threads", "1", "-c:v", codec,
            "-g", "9", "-bf", "2", "-q:v", "4", "-cmp", str(metric), "-subcmp", str(metric),
            "-mbcmp", str(metric)]
    if exact:
        args += ["-flags", "+bitexact"]
    return subprocess.check_output([ffmpeg, *args, "-f", fmt, "pipe:1"], input=data)


def encoder_probe(stock, archive, work):
    output = work / "encoder"
    command = ["make", "-s", "-f", "Makefile", "-f", HERE.parent / "h26x/service_check.mk"]
    if "#define CONFIG_GPL 1" in (stock / "config.h").read_text().splitlines():
        extra = work / "gpl.mk"
        extra.write_text(f"{output}: FF_EXTRALIBS += {archive.with_name('libvive_me_cmp_gpl.a')}\n")
        command += ["-f", extra]
    subprocess.run([*command, f"CHECK_SOURCE={HERE / 'encoder_check.c'}", f"CHECK_LIB={archive}",
                    f"CHECK_OUT={output}", output], cwd=stock, check=True)
    subprocess.run([output], check=True)


def missing_intra_slice(stock, candidate):
    # Losing part of a later I-picture makes concealment compare surviving
    # macroblocks to both the reference and the row below with the selected SAD.
    data = pictures(128, 96, 12)
    source = subprocess.check_output([stock, "-nostdin", "-v", "error", "-f", "rawvideo",
        "-pixel_format", "yuv420p", "-video_size", "128x96", "-framerate", "25", "-i", "pipe:0",
        "-an", "-threads", "1", "-c:v", "mpeg2video", "-g", "3", "-bf", "0", "-q:v", "4",
        "-sc_threshold", "1000000000", "-f", "mpeg2video", "pipe:1"], input=data)
    units = [(m.start(), m[1][0]) for m in re.finditer(rb"\x00\x00\x01(.)", source, re.S)]
    picture, intra = -1, False
    for (start, code), (end, _) in zip(units, units[1:]):
        if code == 0:
            picture += 1
            intra = (source[start + 5] >> 3) & 7 == 1
        elif picture > 0 and intra and code == 3:
            damaged = source[:start] + source[end:]
            break
    else:
        raise ValueError("encoder produced no noninitial intra picture with three slices")

    def decode(binary):
        p = subprocess.run([binary, "-v", "warning", "-threads", "1", "-ec", "3", "-f", "mpegvideo",
                            "-i", "pipe:0", "-an", "-bitexact", "-f", "framecrc", "pipe:1"],
                           input=damaged, capture_output=True, check=True)
        return p.stdout, re.sub(rb"(?<= @ )0x[0-9a-fA-F]+", b"<context>", p.stderr)

    expected, observed = decode(stock), decode(candidate)
    frames = sum(line.startswith(b"0,") for line in expected[0].splitlines())
    if expected != observed or frames != 12:
        raise ValueError(f"damaged MPEG-2 intra picture differed or decoded only {frames} frames")
    print(f"damaged MPEG-2 intra picture matched across {frames} frames", flush=True)


def check(stock, candidate, archive, scores_only=False):
    with TemporaryDirectory(prefix="ffmpeg-me-cmp-") as work, ThreadPoolExecutor() as pool:
        jobs = [pool.submit(probe, build, Path(work) / name) for build, name in
                ((stock, "stock"), (candidate, "checked"))]
        a, b = [job.result() for job in jobs]
        for i, (expected, observed) in enumerate(zip_longest(a, b)):
            if expected != observed:
                raise ValueError(f"metric record {i}: stock {expected!r}, checked {observed!r}")
        print(f"{len(a)} callback records matched on native and portable CPU selections", flush=True)
        encoder_probe(stock, archive, Path(work))
        if scores_only:
            return
        missing_intra_slice(stock / "ffmpeg", candidate / "ffmpeg")
        data = pictures()
        metrics = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15]
        if "#define CONFIG_GPL 1" in (stock / "config.h").read_text().splitlines():
            metrics.append(14)
        cases = [(codec, metric, exact) for codec in ("mpeg1video", "mpeg2video", "mpeg4")
                 for metric in metrics for exact in (False, True)]

        def compare(case):
            left = encode(stock / "ffmpeg", *case, data)
            right = encode(candidate / "ffmpeg", *case, data)
            if not left or left != right:
                raise ValueError(f"different encoded bytes for {case}")
            return len(left)

        sizes = list(pool.map(compare, cases))
        print(f"{len(sizes)} MPEG encodes matched in all {sum(sizes)} bytes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--archive", type=Path, help="registered library, defaults to the dedicated build output")
    parser.add_argument("--scores-only", action="store_true")
    args = parser.parse_args()
    candidate = args.candidate.resolve()
    archive = args.archive.resolve() if args.archive else candidate.parent / "link/libvive_me_cmp.a"
    check(args.stock.resolve(), candidate, archive, args.scores_only)
