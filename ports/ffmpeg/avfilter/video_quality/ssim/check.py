"""Compare registered SSIM frame data, exported scores, statistics and framesync behavior."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

from upstream.api_client import build_test_client


def raw_case(layout, width, height, depth, frames, ref=False):
    hshift, vshift = {"420": (1, 1), "422": (1, 0), "444": (0, 0), "440": (0, 1),
                      "411": (2, 0), "410": (2, 2), "gbr": (0, 0), "gray": (0, 0)}[layout]
    mask = (1 << depth) - 1
    buf = bytearray()
    for frame in range(frames):
        for ch in range(1 if layout == "gray" else 3):
            sx, sy = (hshift, vshift) if ch else (0, 0)
            for y in range((height + (1 << sy) - 1) >> sy):
                for x in range((width + (1 << sx) - 1) >> sx):
                    sample = ((x * 401 + y * 109 + frame * 939 + ch * 1217) ^
                              ((x * y * 137) << (frame % 4))) & mask
                    if ref and frame != 1 and (x + 3 * y + ch) % 7 < 5:
                        sample = sample ^ (mask if frame % 2 else (mask >> 3))
                    buf.extend(sample.to_bytes(1 if depth == 8 else 2, sys.byteorder))
    return bytes(buf)


def run_pair(stock, checked, root, layout, fmt, width, height, depth, threads, options="", refs=4, scalar=False):
    originals = [raw_case(layout, width, height, depth, 4), raw_case(layout, width, height, depth, refs, True)]
    paths = [root / "main.yuv", root / "ref.yuv"]
    for path, data in zip(paths, originals):
        path.write_bytes(data)
    observations = []
    for binary in (stock, checked):
        meta, stats = root / "metadata.txt", root / "stats.txt"
        for path in (meta, stats):
            path.unlink(missing_ok=True)
        args = [binary, "-hide_banner", "-nostdin", "-nostats", "-filter_complex_threads", str(threads)]
        if scalar:
            args += ["-cpuflags", "0"]
        for path in paths:
            args += ["-f", "rawvideo", "-pixel_format", fmt, "-video_size", f"{width}x{height}",
                     "-framerate", "7", "-i", path]
        graph = f"[0:v][1:v]ssim=stats_file={stats}{options},metadata=mode=print:file={meta}[out]"
        args += ["-filter_complex", graph, "-map", "[out]", "-fps_mode", "passthrough", "-threads:v", "1",
                 "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1"]
        run = subprocess.run(args, capture_output=True)
        if run.returncode:
            raise RuntimeError(run.stderr.decode())
        lines = [line.split("] SSIM ", 1)[1] for line in run.stderr.decode().splitlines() if "] SSIM " in line]
        stats_data = stats.read_text()
        metadata = meta.read_text()
        expected = originals[0][:len(run.stdout)]
        if not run.stdout or run.stdout != expected:
            raise ValueError(f"{fmt}: SSIM altered input frame samples")
        if not stats_data or not lines or metadata.count("lavfi.ssim.All=") != len(stats_data.splitlines()):
            raise ValueError(f"{fmt}: missing per-frame measurements or summary")
        observations.append((run.stdout, metadata, stats_data, lines))
    if observations[0] != observations[1]:
        for name, want, got in zip(("pixels", "metadata", "stats", "summary"), *observations):
            if want != got:
                a = str(want).splitlines()
                b = str(got).splitlines()
                first = next(((x,y) for x,y in zip(a,b) if x!=y), (str(len(a)),str(len(b))))
                raise ValueError(f"{fmt} {width}x{height} {options} {name}: {first}")
    return len(observations[0][2].splitlines())


def check(stock, checked, native=False):
    endian = "le" if sys.byteorder == "little" else "be"
    cases = [("gray", "gray", 39, 37, 8, 3), ("420", "yuv420p", 45, 33, 8, 4),
             ("422", "yuv422p", 68, 52, 8, 3), ("444", "yuv444p", 23, 17, 8, 1),
             ("440", "yuv440p", 63, 42, 8, 4), ("411", "yuv411p", 52, 27, 8, 2),
             ("410", "yuv410p", 73, 52, 8, 3), ("gbr", "gbrp", 51, 33, 8, 2),
             ("420", "yuv420p9"+endian, 53, 37, 9, 2), ("422", "yuv422p10"+endian, 61, 40, 10, 4),
             ("444", "yuv444p12"+endian, 39, 31, 12, 1), ("gray", "gray14"+endian, 30, 24, 14, 3),
             ("gbr", "gbrp16"+endian, 51, 37, 16, 3),
             ("gray", "gray", 4, 4, 8, 1), ("420", "yuv420p", 15, 19, 8, 2)]
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        rows = sum(run_pair(stock, checked, root, *case) for case in cases)
        rows += run_pair(stock, checked, root, *cases[2], scalar=True)
        for opts in (":eof_action=pass", ":shortest=1", ":enable='not(eq(n,2))'"):
            rows += run_pair(stock, checked, root, *cases[1], options=opts, refs=2)
        if native:
            source = Path(__file__).with_name("live.c")
            traces = []
            for tag, binary in (("ref",stock),("checked",checked)):
                exe = build_test_client(binary.resolve().parent, source, root / tag)
                run = subprocess.run([exe], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                if run.returncode:
                    raise RuntimeError(f"{tag} native client failed ({run.returncode}): {run.stdout.decode()}")
                traces.append(run.stdout)
            if traces[0] != traces[1]:
                for a, b in zip(traces[0].splitlines(), traces[1].splitlines()):
                    if a != b:
                        raise ValueError(f"linked SSIM output differs: {a!r} and {b!r}")
                raise ValueError("linked SSIM event counts differ")
            probe = build_test_client(checked.resolve().parent, Path(__file__).with_name("planes_test.c"),
                                      root / "planes")
            subprocess.run([probe], check=True)
            print("ssim: 64 native frames match across scalar/host dispatch, signed strides and four rounding modes")
    print(f"ssim: {len(cases)+4} real-frame comparisons, {rows} measured frames, matching metadata/stats/summaries")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("checked", type=Path)
    parser.add_argument("--native", action="store_true")
    opts = parser.parse_args()
    check(opts.stock, opts.checked, opts.native)
