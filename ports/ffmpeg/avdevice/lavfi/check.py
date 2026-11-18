"""Compare registered filter-device packets and native media made entirely by test generators."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile


def run(build, tool, args):
    p = subprocess.run([build / tool, "-v", "error", *args], capture_output=True)
    return p.returncode, p.stdout, re.sub(rb"@ 0x[0-9a-fA-F]+", b"@ context", p.stderr)


def compare(builds, tool, args):
    a, b = [run(build, tool, args) for build in builds]
    assert a == b, (tool, args, a[0], b[0], a[1][:550], b[1][:550], a[2], b[2])
    return a


def check(builds, work):
    audio = "sine=frequency=213:sample_rate=8000:duration=0.41"
    video = "testsrc=size=17x13:rate=7:duration=0.55"
    graphs = {
        "audio": audio, "video": video, "reordered": audio + "[out1];" + video + "[out0]",
        "caption-stream": video + "[out+subcc]",
        "negative-timestamps": audio + ",asetpts=PTS-2048[out0];" + video + ",setpts=PTS-2[out1]",
        "audio-metadata": audio + ",ametadata=mode=add:key=artist:value=test",
        "video-metadata": video + ",metadata=mode=add:key=artist:value=test",
        "ties": audio + "[out0];" + audio + "[out1]",
    }
    rows = {}
    probe = ["-show_streams", "-show_packets", "-show_entries",
             "stream=index,codec_name,codec_type,width,height,sample_rate,channels,time_base:packet=stream_index,pts,duration,size,flags,side_data_list",
             "-of", "json"]
    for name, graph in graphs.items():
        args = ["-f", "lavfi", "-i", graph]
        code, raw, _ = compare(builds, "ffprobe", [*args, *probe])
        assert code == 0, (name, raw)
        data = json.loads(raw)
        assert data["packets"]
        media = [s["codec_type"] for s in data["streams"]]
        if name == "reordered": assert media == ["video", "audio"]
        if name == "caption-stream": assert media == ["video", "subtitle"]
        crc = ["-nostdin", *args, "-map", "0:v?", "-map", "0:a?", "-c:v", "rawvideo", "-c:a", "pcm_s16le", "-f", "framecrc", "pipe:1"]
        code, output, _ = compare(builds, "ffmpeg", crc)
        assert code == 0 and output, (name, output)
        rows[name] = [len(data["streams"]), len(data["packets"]), len(output)]
    for label in ("out", "out0", "out-0", "out+0", "out 0", "out00", "out+subcc", "out0+subcc",
                  "out1", "out-1", "outx", "out0+bad", "wrong"):
        code, _, _ = compare(builds, "ffprobe", ["-f", "lavfi", "-i", audio + "[" + label + "]", *probe])
        good = label in ("out","out0","out-0","out+0","out 0","out00","out+subcc","out0+subcc")
        assert (code == 0) == good, label
    for graph in (audio + "[out0];" + video + "[out0]", "anull", "missing_filter[out]", audio + "[ignored]"):
        code, _, _ = compare(builds, "ffprobe", ["-f", "lavfi", "-i", graph, *probe])
        assert code != 0, graph
    file = work / "graph.txt"
    file.write_text(graphs["reordered"])
    for opts, ok in ((["-graph_file", str(file)], True), (["-graph", audio], True),
                     (["-graph", audio, "-graph_file", str(file)], False),
                     (["-graph_file", str(work / "absent")], False)):
        code, _, _ = compare(builds, "ffprobe", ["-f", "lavfi", *opts, "-i", "synthetic", *probe])
        assert (code == 0) == ok
    return rows


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--vive", type=Path, required=True)
    args = p.parse_args()
    with tempfile.TemporaryDirectory() as d:
        print(json.dumps(check((args.stock.resolve(), args.vive.resolve()), Path(d)), indent=2))
