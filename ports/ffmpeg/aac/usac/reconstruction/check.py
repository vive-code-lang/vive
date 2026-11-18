"""Compare USAC reconstruction with the pinned FFmpeg 8.1.1 decoder."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import filecmp
import json
from pathlib import Path
import shlex
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from aac.usac.reconstruction import build
from upstream.avclient import client_link

UNIT = Path("libavcodec/aac/aacdec_usac.c")
OBJ = UNIT.with_suffix(".o")


def command(build_dir, target, changed, marker):
    lines = subprocess.check_output(["make", "-snW", changed, "V=1", target],
                                    cwd=build_dir, text=True).splitlines()
    return next(shlex.split(row) for row in lines if marker in row)


def compile_unit(target, source_root, source, out, includes, extra=()):
    cmd = command(target, OBJ, Path("src") / UNIT, " -c -o ")
    cmd = cmd[:cmd.index("-MMD")] + ["-I", includes, "-I", (source_root / UNIT).parent,
                                     *extra, "-c", source, "-o", out]
    subprocess.run(cmd, cwd=target, check=True)


def link(target, dest, objects, archive=None, program=False):
    if program:
        cmd = command(target, "ffmpeg_g", "libavformat/libavformat.a", " -o ffmpeg_g ")
        output = "ffmpeg_g"
    else:
        cmd = client_link(target)
        output = "ffprobe_g"
    cmd[cmd.index(output)] = dest
    pos = cmd.index("-lavcodec")
    cmd[pos:pos] = objects
    if archive:
        cmd.append(archive)
    subprocess.run(cmd, cwd=target, check=True)


def prepare(root, out, core, cc):
    inc = out / "native"
    archive = build.library(inc, core / ".lake/build/bin/nativeC", cc, core / "runtime")
    for arm in ("stock", "vive"):
        target, src = root / arm, root / ("src-" + arm)
        source = src / UNIT
        obj = out / (arm + "-usac.o")
        if arm == "vive":
            if "vive_usac_reconstruction_adapter.h" not in source.read_text():
                staged = out / "aacdec_usac.c"
                subprocess.run(["patch", "-s", "-F", "0", "-o", staged, source,
                                HERE / "ffmpeg.patch"], check=True)
                source = staged
            compile_unit(target, src, source, obj, inc)
            link(target, out / "vive-ffmpeg", [obj], archive, program=True)
        oracle_obj = out / (arm + "-oracle.o")
        compile_unit(target, src, HERE / "oracle.c", oracle_obj, inc,
                     ['-DUSAC_ORACLE_SOURCE="' + str(source) + '"'])
        lib = archive if arm == "vive" else None
        link(target, out / (arm + "-oracle"), [oracle_obj], lib)
        client = [HERE / "frames.c", "-I", target, "-I", src]
        if arm == "vive":
            client.append(obj)
        link(target, out / (arm + "-frames"), client, lib)


def execute(cmd, path):
    with path.open("wb") as data, path.with_suffix(path.suffix + ".log").open("wb") as log:
        return subprocess.run(cmd, stdout=data, stderr=log).returncode


def audio_frames(path):
    count = 0
    with path.open("rb") as data:
        while header := data.read(16):
            length, channels, _ = struct.unpack("<IIq", header)
            data.seek(length * channels * 4, 1)
            count += 1
        if data.tell() != path.stat().st_size:
            raise ValueError(f"truncated frame in {path}")
    return count


def qualify(root, out, samples):
    states = {}
    for arm in ("stock", "vive"):
        states[arm] = execute([out / (arm + "-oracle")], out / (arm + ".oracle"))
    equal = filecmp.cmp(out / "stock.oracle", out / "vive.oracle", shallow=False)
    result = {"direct": {"exit": states, "bytes": (out / "stock.oracle").stat().st_size,
                         "equal": equal, "cases": 96}, "streams": {}}

    def stream(path):
        # The 8.1.1 decoder refuses this extension at avcodec_open2.
        unsupported = path.name == "Ext_2_c1_Ln_0x03.mp4"
        row = {}
        for form in ("frames", "pcm"):
            outputs, exits = [], []
            for arm in ("stock", "vive"):
                command = [out / (arm + "-frames"), path]
                if form == "pcm":
                    ff = root / "stock/ffmpeg" if arm == "stock" else out / "vive-ffmpeg"
                    command = [ff, "-v", "error", "-nostdin", "-i", path, "-map", "0:a:0",
                               "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1"]
                target = out / (arm + "-" + path.stem + "." + form)
                outputs.append(target)
                exits.append(execute(command, target))
            same = filecmp.cmp(*outputs, shallow=False)
            bytes_out = outputs[0].stat().st_size
            expected = (exits == [0, 0] and bytes_out > 0)
            if unsupported:
                expected = exits[0] == exits[1] != 0 and bytes_out == 0
                if form == "frames":
                    for target in outputs:
                        text = target.with_suffix(".frames.log").read_text()
                        expected &= "loudnessInfoV1 is not implemented" in text and "avcodec_open2 returned" in text
            row[form] = {"exit": exits, "equal": same, "bytes": bytes_out, "expected": expected}
            if form == "frames":
                row["audio_frames"] = audio_frames(outputs[0])
        return path.name, row

    inputs = sorted([*samples.glob("*.mp4"), *samples.glob("*.m4a")])
    if not inputs:
        raise ValueError(f"no USAC input files in {samples}")
    with ThreadPoolExecutor() as pool:
        result["streams"] = dict(pool.map(stream, inputs))
    (out / "results.json").write_text(json.dumps(result, indent=2) + "\n")
    return (equal and states == {"stock": 0, "vive": 0}
            and all(row[form]["equal"] and row[form]["expected"] for row in result["streams"].values()
                    for form in ("frames", "pcm")))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--samples", type=Path, required=True)
    parser.add_argument("--core", type=Path, default=HERE.parents[4] / "core")
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    dest = args.out.resolve()
    dest.mkdir(parents=True, exist_ok=True)
    prepare(args.build.resolve(), dest, args.core.resolve(), args.cc)
    raise SystemExit(not qualify(args.build.resolve(), dest, args.samples.resolve()))
