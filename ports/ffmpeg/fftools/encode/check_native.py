"""Compare native encoder statistics, subtitle packets and mux-boundary timestamps."""
import argparse
import errno
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check import video
sys.path.insert(0, str(HERE.parent))
from qualify import compile_command


def compile_unit(stock, unit, source, obj, flags):
    original = f"src/fftools/{unit}.c"
    cc = compile_command(stock, original, f"fftools/{unit}.o")
    cc[cc.index(original)] = str(source)
    cc[1:1] = flags
    for flag, value in [("-o", obj), ("-MT", obj), ("-MF", obj.with_suffix(".d"))]:
        cc[cc.index(flag) + 1] = str(value)
    subprocess.run(cc, cwd=stock, check=True)


def check(stock, candidate):
    native = (stock / "src").resolve()
    with tempfile.TemporaryDirectory() as scratch:
        work = Path(scratch)
        mux = (native / "fftools/ffmpeg_mux.c").read_text()
        anchor = "    *latency = 0;"
        probe = r'''
    if (pkt->opaque_ref) {
        const FrameData *fd = (const FrameData *)pkt->opaque_ref->data;
        fprintf(stderr, "encoder-probe pts=%"PRId64" pre=%"PRId64" post=%"PRId64" mux=%"PRId64"\n",
                pkt->pts, fd->wallclock[LATENCY_PROBE_ENC_PRE], fd->wallclock[LATENCY_PROBE_ENC_POST],
                av_gettime_relative());
    }
'''
        assert mux.count(anchor) == 1
        observed = work / "mux.c"
        observed.write_text(mux.replace(anchor, probe + anchor))
        includes = ["-I" + str(native / "fftools")]
        compile_unit(stock, "ffmpeg_mux", observed, work / "mux.o", includes)
        prototype = work / "entry.h"
        prototype.write_text("int encoder_fixture_cli_main(int, char **);\n")
        compile_unit(stock, "ffmpeg", native / "fftools/ffmpeg.c", work / "main.o",
                     [*includes, "-include", str(prototype), "-Dmain=encoder_fixture_cli_main"])
        results = []
        comparison = {}
        for name in ("stock", "candidate"):
            src = native / "fftools/ffmpeg_enc.c"
            flags = list(includes)
            if name == "candidate":
                src = candidate / "source/fftools/ffmpeg_enc.c"
                flags[:0] = ["-I" + str(candidate / "link"), "-I" + str(candidate / "source")]
            compile_unit(stock, "ffmpeg_enc", HERE / "native_fixture.c", work / "enc.o",
                         [*flags, f'-DENCODER_SOURCE="{src}"'])
            link = compile_command(stock, "libavformat/libavformat.a", "ffmpeg_g")
            for unit, obj in [("ffmpeg", "main.o"), ("ffmpeg_mux", "mux.o"), ("ffmpeg_enc", "enc.o")]:
                link[link.index("fftools/" + unit + ".o")] = str(work / obj)
            if name == "candidate":
                for i, arg in enumerate(link):
                    if arg.startswith("fftools/") and arg.endswith(".o") and (candidate / arg).exists():
                        link[i] = str(candidate / arg)
                end = max(i for i, a in enumerate(link) if a.endswith(".o")) + 1
                link[end:end] = [str(a) for a in sorted((candidate / "link").glob("*.a"))]
            exe = work / name
            link[link.index("-o") + 1] = str(exe)
            subprocess.run(link, cwd=stock, check=True)
            for case, args, inp in [
                ("encoding-stats", ["--stats-fixture"], b""),
                ("video-stats", ["--vstats-fixture"], b""),
                ("ass-rectangles", ["--ass-fixture"], b""),
                ("dvb-draw-clear", ["--dvb-fixture"], b""),
                ("packet-timestamps", ["-nostdin", "-hide_banner", "-nostats", "-debug_ts", "-i", "pipe:0",
                                      "-threads", "1", "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1"], video(11)),
            ]:
                p = subprocess.run([exe, *args], cwd=work, input=inp, capture_output=True)
                if p.returncode:
                    raise RuntimeError((case, exe, p.returncode, p.stderr[-1500:]))
                if name == "stock":
                    comparison[case] = p.stdout
                if not p.stdout or comparison[case] != p.stdout:
                    raise ValueError((case, name))
                row = dict(case=case, binary=name, exit_code=0, bytes=len(p.stdout))
                if case in ("encoding-stats", "video-stats"):
                    expected = f"fopen: {os.strerror(errno.ENOENT)}\n".encode() if case == "video-stats" else b""
                    if p.stderr != expected:
                        raise ValueError((case, name, p.stderr, expected))
                    row["stderr_bytes"] = len(p.stderr)
                if case == "packet-timestamps":
                    marks = [tuple(map(int, m)) for m in re.findall(
                        rb"encoder-probe pts=(-?\d+) pre=(-?\d+) post=(-?\d+) mux=(-?\d+)", p.stderr)]
                    assert [m[0] for m in marks] == list(range(11)), marks
                    assert all(0 < pre <= post <= mux_time for _, pre, post, mux_time in marks), marks
                    row["ordered_packets"] = len(marks)
                results.append(row)
            # Device discovery is controlled; AVBufferRef ownership is native.
            hw_obj = work / "hardware.o"
            compile_unit(stock, "ffmpeg_enc", HERE / "hardware_fixture.c", hw_obj,
                         [*flags, f'-DENCODER_SOURCE="{src}"'])
            link[link.index(str(work / "enc.o"))] = str(hw_obj)
            hw_exe = work / (name + "-hardware")
            link[link.index("-o") + 1] = str(hw_exe)
            subprocess.run(link, cwd=stock, check=True)
            hw = subprocess.check_output([hw_exe]).splitlines()
            if name == "stock":
                comparison["hardware"] = hw
            if not hw or hw != comparison["hardware"]:
                raise ValueError(("hardware context selection", name, hw))
            results.append(dict(case="hardware-context-selection", binary=name, exit_code=0,
                                observations=[line.decode() for line in hw]))
        return results


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock_build", type=Path)
    p.add_argument("candidate_build", type=Path)
    args = p.parse_args()
    print(json.dumps(check(args.stock_build.resolve(), args.candidate_build.resolve()), indent=2))
