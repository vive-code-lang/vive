"""Compare actual filter negotiation, packet data and reference ownership on two FFmpeg builds."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from upstream.api_client import build_test_client

HERE = Path(__file__).resolve().parent
VIDEO = "testsrc=size=32x24:rate=6"
AUDIO = "sine=frequency=1301:sample_rate=32000"


def graph(program, source, filtergraph, *, audio=False, refusal=False, flags=()):
    codec = ["-c:a", "pcm_s16le"] if audio else ["-c:v", "rawvideo"]
    cmd = [program, "-v", "error", "-nostdin", *flags]
    if refusal:
        cmd.append("-noauto_conversion_filters")
    cmd.extend(["-f", "lavfi", "-i", source, "-filter_complex", filtergraph,
                "-map", "[out]", "-frames:a" if audio else "-frames:v", "3", *codec, "-f", "framecrc", "-"])
    p = subprocess.run(cmd, capture_output=True)
    if refusal and p.returncode == 0 or not refusal and p.returncode:
        raise RuntimeError(f"{cmd}: exit={p.returncode}\n{p.stderr.decode()}")
    if not refusal and len([line for line in p.stdout.splitlines() if not line.startswith(b"#")]) != 3:
        raise ValueError(f"expected three packets: {p.stdout!r}")
    if refusal and b"do not have a common format" not in p.stderr:
        raise ValueError(f"unexpected graph refusal: {p.stderr!r}")
    return p.returncode, p.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    args = parser.parse_args()
    builds = [exe.resolve().parent for exe in (args.stock, args.selected)]
    with tempfile.TemporaryDirectory() as tmp:
        traces = []
        for i, build in enumerate(builds):
            client = build_test_client(build, HERE / "observe.c", Path(tmp) / f"observe-{i}")
            traces.append(subprocess.check_output([client]))
        assert traces[0] == traces[1], "list state or failure propagation differs"
        lines = traces[0].splitlines()
        print(sum(s.startswith(b"connect ") for s in lines), "connector states;",
              sum(s.startswith(b"default ") for s in lines), "default queries")
    color_graph = "[0:v]format=pix_fmts=yuv420p:color_spaces=bt709:color_ranges=tv,hflip[out]"
    cases = [
        (VIDEO, "[0:v]null[out]", False, False),
        ("testsrc2=size=32x24:rate=6", color_graph, False, False),
        (VIDEO, "[0:v]split[a][b];[a]vflip[x];[b]hflip[y];[x][y]hstack[out]", False, False),
        (VIDEO, "[0:v]format=rgba:alpha_modes=straight[out]", False, False),
        (VIDEO, "[0:v]grayworld[out]", False, False),
        (VIDEO, "[0:v]format=gray[out]", False, True),
        (AUDIO, "[0:a]anull[out]", True, False),
        (AUDIO, "[0:a]aformat=sample_fmts=s16:sample_rates=32000:channel_layouts=mono,volumedetect[out]", True, False),
        (AUDIO, "[0:a]aemphasis,aformat=sample_fmts=s16:channel_layouts=stereo[out]", True, False),
        (AUDIO, "[0:a]asplit[a][b];[a][b]amix=inputs=2[out]", True, False),
        (AUDIO, "[0:a]aformat=sample_fmts=fltp:channel_layouts=stereo[out]", True, True),
    ]
    for source, chain, audio, refusal in cases:
        outputs = [graph(b / "ffmpeg", source, chain, audio=audio, refusal=refusal) for b in builds]
        assert outputs[0] == outputs[1], chain
    # The stock x86 build without external assembly can emit different RGB-to-YUV
    # bytes on successive invocations. Use its C conversion for this pixel comparison.
    outputs = [graph(b / "ffmpeg", VIDEO, color_graph, flags=("-cpuflags", "0")) for b in builds]
    assert outputs[0] == outputs[1], color_graph
    print("10 three-packet framecrc graphs and 2 negotiation refusals matched")


if __name__ == "__main__":
    main()
