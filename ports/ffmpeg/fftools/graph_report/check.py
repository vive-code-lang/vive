"""Compare the pinned command's execution graph reports and writer failures."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from native_fixture import compare_fixture

FORMATS = ("default", "compact", "csv", "flat", "ini", "json", "xml", "mermaid", "mermaidhtml")


def command_reports(stock, candidate):
    video = ["-f", "rawvideo", "-pixel_format", "rgb24", "-video_size", "8x4", "-framerate", "2", "-i"]
    audio = ["-f", "s16le", "-ar", "8000", "-ac", "1", "-i"]
    sink = ["-f", "null", "out.null"]
    common = ["-y", "-hide_banner", "-nostdin", "-v", "error", "-filter_complex_threads", "1",
              "-filter_threads", "1", "-print_graphs_file", "-"]
    cases = [
        ("colliding-node-ids", [*video, "cam.raw", "-filter_complex",
                                "[0:v]null@same-dash,null@same_dash[out-a]", "-map", "[out-a]", *sink]),
        ("two-input-two-output", [*video, "cam.raw", *video, "side.raw", "-filter_complex",
                                  "[0:v][1:v]hstack,split=2[out-a][out_a]", "-map", "[out-a]", "-map", "[out_a]", *sink]),
        ("implicit-input", [*video, "cam.raw", "-filter_complex", "null[out]", "-map", "[out]", *sink]),
        ("simple-audio", [*audio, "one.pcm", "-af", "volume=0.75,aformat=sample_fmts=s16", *sink]),
        ("source-only", ["-filter_complex", "color=size=8x4:rate=2:duration=0.5[out]", "-map", "[out]", *sink]),
        ("mixed-streams", ["-bitexact", *audio, "audio.PCM?cache.bin", "-f", "srt", "-i", ".subtitle",
                           "-map", "0:a", "-map", "1:s", "-c:a", "copy", "-c:s", "ass",
                           "-f", "matroska", "mix.MKV#other",
                           "-map", "1:s", "-c:s", "copy", "-f", "srt", "clip."]),
    ]
    sizes = {}
    with tempfile.TemporaryDirectory(prefix="ffmpeg-graph-report-") as scratch:
        work = Path(scratch)
        (work / "cam.raw").write_bytes(bytes(range(96)) * 2)
        (work / "side.raw").write_bytes(bytes(reversed(range(96))) * 2)
        (work / "one.pcm").write_bytes(bytes(range(64)) * 5)
        (work / "audio.PCM?cache.bin").write_bytes(bytes(range(256)))
        (work / ".subtitle").write_text("1\n00:00:00,000 --> 00:00:00,010\nVive\n")
        for case, options in cases:
            sizes[case] = {}
            for fmt in FORMATS:
                args = [*common, "-print_graphs_format", fmt, *options]
                a, b = (subprocess.run([build / "ffmpeg", *args], cwd=work, capture_output=True, check=True)
                        for build in (stock, candidate))
                if not a.stdout or a.stdout != b.stdout or a.stderr != b.stderr:
                    raise AssertionError((case, fmt, a.stderr, b.stderr, len(a.stdout), len(b.stdout)))
                sizes[case][fmt] = len(b.stdout)
                if fmt == "json" and case == "colliding-node-ids":
                    nodes = json.loads(b.stdout)["graphs"][0]["filters"]
                    ids = [f["filter_inputs"][0]["filter_id"] for f in nodes if f["filter_name"] == "null"]
                    assert len(ids) == 2 and ids[0] == ids[1]
                if fmt == "json" and case == "two-input-two-output":
                    graph, = json.loads(b.stdout)["graphs"]
                    assert len(graph["graph_inputs"]) == 2 and len(graph["graph_outputs"]) == 2
                if fmt == "json" and case == "mixed-streams":
                    links = json.loads(b.stdout)["streamlinks"]
                    assert [l["operation"] for l in links] == ["Stream Copy", "Transcode", "Stream Copy"]
    return sizes


def native_reports(stock, candidate):
    def compare(name):
        return compare_fixture(stock, candidate, "graph/graphprint", HERE / (name + "_fixture.c"),
                               include_dirs=[stock / "src/fftools/graph"])
    streams = compare("stream")
    graph = json.loads(streams)
    files = graph["inputfiles"]
    assert [f.get("file_extension") for f in files] == [None, None, "X", None, "zst", None, "ext", None, None]
    names = [s["name"] for s in files[-2]["inputstreams"]]
    assert names[:4] == ["AB-Z9" * 51, "Attachment", "Data", ""]
    assert graph["outputfiles"][0]["outputstreams"][0]["name"] == "unknown"
    media = compare("media")
    node, = json.loads(media)["graphs"][0]["filters"]
    unknown, hardware, partial, missing, subtitles, audio = node["filter_inputs"]
    assert node["hw_device_type"] == "videotoolbox"
    assert unknown["format"] == "?" and hardware["format"] == "videotoolbox_vld | gray"
    frames = hardware["hw_frames_context"]
    assert frames["sw_pixel_format_alias"] == "gray8,y8" and frames["initial_pool_size"] == 6
    assert "format" not in partial and partial["hw_frames_context"]["sw_pixel_format"] == "gray"
    assert "hw_frames_context" not in missing
    assert subtitles["size"] == "17x19" and audio["channel_layout"] == "stereo"
    document = compare("document")
    return {"streams": len(streams), "media": len(media), "document": len(document)}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock_build", type=Path)
    p.add_argument("candidate_build", type=Path)
    options = p.parse_args()
    stock, candidate = options.stock_build.resolve(), options.candidate_build.resolve()
    print(json.dumps({"reports": command_reports(stock, candidate), "native_bytes": native_reports(stock, candidate)}, indent=2))
