"""Compare the pinned public timecode ABI, then create and inspect a real MOV timecode track."""
import argparse
from itertools import zip_longest
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.native_probe import recipe, relink
from avutil.timecode.build import INTERNAL, PUBLIC


def observations(build, executable):
    source = (build / "src").resolve()
    obj = executable.with_suffix(".o")
    compiler = recipe(build, "libavutil/libavutil.a", "ffmpeg_g")[0]
    subprocess.run([compiler, "-std=c11", "-I", build, "-I", source, "-c", HERE / "check.c", "-o", obj],
                   check=True)
    relink(build, obj, executable, probe=True)
    with executable.with_suffix(".out").open("wb") as output:
        subprocess.run([executable], stdout=output, check=True)
    return executable.with_suffix(".out")


def compare(stock, checked, stream):
    for unit, roots in (("timecode", PUBLIC), ("timecode_internal", INTERNAL)):
        syms = subprocess.check_output(["nm", "-u", checked / "libavutil" / (unit + ".o")], text=True)
        assert all("vive_" + name in syms for name in roots), unit
    with tempfile.TemporaryDirectory() as name:
        directory = Path(name)
        a = observations(stock, directory / "stock")
        b = observations(checked, directory / "surface")
        count = 0
        with a.open("rb") as control, b.open("rb") as candidate:
            for old, new in zip_longest(control, candidate):
                count += 1
                if old != new:
                    raise AssertionError(f"case {count}\nstock   {old!r}\nSurface {new!r}")
        print(f"{count} public timecode observations and diagnostics matched")
        if stream:
            rows = []
            for index, build in enumerate((stock, checked)):
                path = directory / f"sample{index}.mov"
                subprocess.run([build / "ffmpeg", "-v", "error", "-r", "30000/1001", "-f", "hevc",
                                "-i", stream, "-map", "0:v:0", "-c", "copy", "-tag:v", "hvc1",
                                "-timecode", "01:17:42;16", "-fflags", "+bitexact", path], check=True)
                data = subprocess.check_output([build / "ffprobe", "-v", "error", "-show_entries",
                                               "stream=codec_type,codec_tag_string:stream_tags=timecode",
                                               "-of", "json", path])
                rows.append((path.read_bytes(), json.loads(data)))
            assert rows[0] == rows[1] and any(s.get("codec_tag_string") == "tmcd"
                                              for s in rows[0][1]["streams"])
            print("MOV timecode track bytes and demuxed metadata matched")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--checked", type=Path, required=True)
    p.add_argument("--stream", type=Path, help="HEVC elementary stream for the MOV comparison")
    a = p.parse_args()
    compare(a.stock.resolve(), a.checked.resolve(), a.stream.resolve() if a.stream else None)
