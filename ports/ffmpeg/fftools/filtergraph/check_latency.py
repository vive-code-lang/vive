"""Read the two live filter timestamps carried to the registered FFmpeg muxer."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from qualify import compile_command


def check(stock, candidate):
    original = (stock / "src").resolve()
    unit = "fftools/ffmpeg_mux"
    anchor = "    *latency = 0;"
    observer = r'''
    if (pkt->opaque_ref) {
        const FrameData *fd = (const FrameData *)pkt->opaque_ref->data;
        fprintf(stderr, "filter-probe pts=%"PRId64" pre=%"PRId64" post=%"PRId64" mux=%"PRId64"\n",
                pkt->pts, fd->wallclock[LATENCY_PROBE_FILTER_PRE],
                fd->wallclock[LATENCY_PROBE_FILTER_POST], av_gettime_relative());
    }
'''
    source = (original / (unit + ".c")).read_text()
    if source.count(anchor) != 1:
        raise ValueError("Cannot locate the pinned mux timestamp observer")
    cc = compile_command(stock, "src/" + unit + ".c", unit + ".o")
    with tempfile.TemporaryDirectory() as scratch:
        work = Path(scratch)
        observed = work / "ffmpeg_mux.c"
        observed.write_text(source.replace(anchor, observer + "\n" + anchor))
        obj = work / "ffmpeg_mux.o"
        cc[1:1] = ["-I" + str(original / "fftools")]
        for option, path in [("-o", obj), ("-MF", obj.with_suffix(".d")), ("-MT", obj)]:
            cc[cc.index(option) + 1] = str(path)
        cc[cc.index("src/" + unit + ".c")] = str(observed)
        subprocess.run(cc, check=True, cwd=stock)
        width, height, n = 24, 16, 11
        pixels = [bytes(((i * 19 + fi * 7 + ch * 39) & 255 for ch in range(3)))
                  for fi in range(n) for i in range(width * height)]
        source_bytes = b"".join(pixels)
        size = width * height
        expected = b"".join(p for i in range(n) for p in reversed(pixels[i * size:(i + 1) * size]))
        results = []
        for name in ("stock", "candidate"):
            link = compile_command(stock, "libavformat/libavformat.a", "ffmpeg_g")
            link[link.index(unit + ".o")] = str(obj)
            if name == "candidate":
                link[link.index("fftools/ffmpeg_filter.o")] = str(candidate / "fftools/ffmpeg_filter.o")
                link[link.index("fftools/cmdutils.o")] = str(candidate / "fftools/cmdutils.o")
                pos = max(i for i, arg in enumerate(link) if arg.endswith(".o")) + 1
                link[pos:pos] = [str(candidate / "link" / a) for a in
                                 ("libvive_ffmpeg_filtergraph.a", "libvive_fftools.a")]
            binary = work / name
            link[link.index("-o") + 1] = str(binary)
            subprocess.run(link, check=True, cwd=stock)
            invocation = [binary, "-nostdin", "-nostats", "-hide_banner", "-debug_ts",
                          "-f", "rawvideo", "-video_size", f"{width}x{height}", "-pix_fmt", "rgb24",
                          "-framerate", "5", "-i", "pipe:0", "-filter_complex", "[0:v]hflip[carry]",
                          "-filter_complex", "[carry]vflip[out]", "-map", "[out]", "-threads", "1",
                          "-c:v", "rawvideo", "-pix_fmt", "rgb24", "-f", "rawvideo", "pipe:1"]
            run = subprocess.run(invocation, input=source_bytes, capture_output=True)
            stamps = [tuple(map(int, m)) for m in re.findall(
                rb"filter-probe pts=(-?\d+) pre=(-?\d+) post=(-?\d+) mux=(-?\d+)", run.stderr)]
            if run.returncode or run.stdout != expected or [r[0] for r in stamps] != list(range(n)):
                raise ValueError((name, run.returncode, [r[0] for r in stamps], run.stderr[-1000:]))
            if not all(0 < pre <= post <= mux for _, pre, post, mux in stamps):
                raise ValueError((name, stamps))
            results.append(dict(binary=name, exit_code=run.returncode, frames=n, bytes=len(run.stdout),
                                packets_with_ordered_filter_timestamps=len(stamps)))
        return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock_build", type=Path)
    parser.add_argument("candidate_build", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.stock_build.resolve(), args.candidate_build.resolve()), indent=2))
