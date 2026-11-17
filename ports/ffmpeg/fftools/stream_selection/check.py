"""Exercise FFmpeg's stream ranking, filtering and explicit mapping with real media."""
import argparse
import json
from pathlib import Path
import re
import struct
import subprocess
import tempfile


def make_inputs(stock, folder):
    paths = []
    for i, (w, h) in enumerate(((8, 8), (16, 16))):
        name = folder / f"v{i}.y4m"
        payload = bytes((j + i * 61) & 255 for j in range(3 * w * h // 2))
        name.write_bytes(f"YUV4MPEG2 W{w} H{h} F25:1 Ip A1:1 C420jpeg\n".encode() +
                         (b"FRAME\n" + payload) * 2)
        paths.append(["-i", name])
    for i, channels in enumerate((1, 2)):
        name = folder / f"a{i}.pcm"
        name.write_bytes(b"".join(struct.pack("<h", (n * (i + 3) + c * 7) % 32767)
                                  for n in range(640) for c in range(channels)))
        paths.append(["-f", "s16le", "-ar", "8000", "-ac", str(channels), "-i", name])
    for i, word in enumerate(("one", "two")):
        name = folder / f"s{i}.srt"
        name.write_text(f"1\n00:00:00,000 --> 00:00:00,040\n{word}\n")
        paths.append(["-i", name])
    files = []
    for default in (0, 1):
        out = folder / f"six-{default}.mkv"
        maps = [arg for n in range(len(paths)) for arg in ("-map", str(n))]
        cmd = [stock, "-v", "error", "-nostdin", *sum(paths, []), *maps,
               "-c:v", "ffv1", "-threads:v", "1", "-c:a", "pcm_s16le", "-c:s", "srt"]
        for kind in ("v", "a", "s"):
            for n in range(2):
                cmd += [f"-disposition:{kind}:{n}", "default" if n == default else "0"]
        subprocess.run([*cmd, out], check=True)
        files.append(out)
    return files


def media(exe, files, where, args):
    cmd = [exe, "-v", "error", "-nostdin", "-y", *(t for f in files for t in ("-i", f)),
           *args, "-c", "copy", "-fflags", "+bitexact", "-f", "matroska", where]
    r = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    return r.returncode, where.read_bytes() if where.exists() else b"", r.stderr


def streams(probe, path):
    fields = "stream=codec_type,width,height,channels"
    result = subprocess.check_output([probe, "-v", "error", "-show_entries", fields, "-of", "json", path])
    return json.loads(result)["streams"]


def check(stock, checked, folder):
    first, second = make_inputs(stock, folder)
    cases = [
        ("within-file-first-default", [first], [], (8, 1, 1)),
        ("within-file-second-default", [second], [], (16, 2, 1)),
        ("across-files", [first, second], [], (16, 2, 1)),
        ("retain-input-order", [second, first], [], (16, 2, 1)),
        ("explicit-video", [first], ["-map", "0:v:1"], (16, 0, 0)),
        ("negative-map", [first], ["-map", "0", "-map", "-0:v:0", "-map", "-0:a:1",
                                   "-map", "-0:s:1"], (16, 1, 1)),
        ("optional-plus-required", [first], ["-map", "0:t?", "-map", "0:a:1"], (0, 2, 0)),
        ("manual-disable", [first], ["-map", "0", "-an", "-sn"], (8, 0, 0)),
        ("auto-disable", [first], ["-vn", "-sn"], (0, 1, 0)),
        ("explicit-subtitle-encoder", [first], ["-map", "0:s:1"], (0, 0, 1)),
        ("invalid-stream", [first], ["-map", "0:400"], None),
        ("missing-label", [first], ["-map", "[missing]"], None),
        ("disable-unmatched-prior-map", [first], ["-map", "0:v:0", "-map", "-0:a"], (8, 0, 0)),
        ("negative-before-map", [first], ["-map", "-0:a", "-map", "0:v"], None),
        ("negative-optional-before-map", [first], ["-map", "-0:a?", "-map", "0:v:1"], (16, 0, 0)),
        ("nonexistent-input-index", [first], ["-map", "2:v"], None),
        ("invalid-stream-specifier", [first], ["-map", "0:bad-specifier"], None),
        ("one-labeled-output-used-twice", [first], ["-filter_complex", "[0:v:0]null[once]",
                                                  "-map", "[once]", "-map", "[once]"], None),
    ]
    rows = []
    for label, files, args, expected in cases:
        out = folder / f"{label}.mkv"
        a, b = [media(exe, files, out, args) for exe in (stock, checked)]
        assert a[0] == b[0] and a[1] == b[1], (label, a[0], b[0], a[2], b[2])
        if expected is None:
            assert a[0] and re.sub(rb"0x[0-9a-f]+", b"<address>", a[2]) == re.sub(
                rb"0x[0-9a-f]+", b"<address>", b[2]), (label, a, b)
            rows.append({"case": label, "status": b[0]})
            continue
        assert not b[0], (label, b[2])
        metadata = streams(stock.parent / "ffprobe", out)
        width = next((x["width"] for x in metadata if x["codec_type"] == "video"), 0)
        channels = next((x["channels"] for x in metadata if x["codec_type"] == "audio"), 0)
        subtitles = sum(x["codec_type"] == "subtitle" for x in metadata)
        assert (width, channels, subtitles) == expected, (label, expected, metadata)
        rows.append({"case": label, "status": 0, "bytes": len(b[1]), "streams": metadata})
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--candidate", type=Path, required=True)
    parser.add_argument("--report", type=Path)
    options = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="ffmpeg-selection-") as folder:
        cases = check(options.stock.resolve(), options.candidate.resolve(), Path(folder))
    if options.report:
        options.report.write_text(json.dumps(cases, indent=2) + "\n")
    print(f"{len(cases)} multi-stream mapping cases matched stock")
