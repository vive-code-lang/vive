"""Compare FFmpeg's stock and checked adapters using the real VVenC encoder."""
import argparse
from array import array
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def source(path):
    with path.open("wb") as output:
        for frame in range(48):
            for plane, width, height in ((0, 128, 96), (1, 64, 48), (2, 64, 48)):
                samples = array("H", ((x * 13 + y * 7 + (x * y >> 2) + frame * 19 + plane * 181
                                       + (120 if (x // 12 + frame // 3 + y // 8) & 1 else 0)) & 1023
                                      for y in range(height) for x in range(width)))
                if sys.byteorder == "big":
                    samples.byteswap()
                output.write(samples.tobytes())


def encode(build, raw, frames, rate, options, target, expected_error=None, *, allow_success=False):
    command = [build / "ffmpeg", "-y", "-hide_banner", "-nostdin", "-loglevel", "error",
               "-f", "rawvideo", "-pixel_format", "yuv420p10le", "-video_size", "128x96",
               "-framerate", rate, "-i", raw, "-frames:v", str(frames), "-c:v", "libvvenc",
               "-threads:v", "1", "-preset", "faster", "-qpa", "0", "-fflags", "+bitexact",
               *options, target]
    run = subprocess.run(command, cwd=target.parent, capture_output=True)
    target.with_suffix(target.suffix + ".stderr").write_bytes(run.stderr)
    if expected_error is not None:
        if not ((allow_success and run.returncode == 0) or (run.returncode and expected_error in run.stderr)):
            raise RuntimeError(f"{target} expected {expected_error!r}, got {run.returncode}: {run.stderr!r}")
    elif run.returncode:
        raise RuntimeError(f"{target} encoder exited {run.returncode}: {run.stderr!r}")
    return run.returncode


def readback(build, path):
    probe = subprocess.check_output([build / "ffprobe", "-v", "error", "-select_streams", "v:0",
        "-show_data_hash", "md5", "-show_entries",
        "packet=pts,dts,duration,size,flags,data_hash:stream=codec_name,profile,level,width,height,"
        "pix_fmt,color_space,color_transfer,color_primaries,extradata_size,extradata_hash",
        "-of", "json", path])
    decoded = subprocess.check_output([build / "ffmpeg", "-v", "error", "-xerror", "-threads", "2",
        "-i", path, "-map", "0:v:0", "-bitexact", "-c:v", "rawvideo", "-threads:v", "1",
        "-f", "framemd5", "-"])
    return json.loads(probe), decoded


POSITIVE = (
    ("intra", "vvc", "25", 10, ("-g", "1", "-qp", "23")),
    ("delayed", "vvc", "30000/1001", 38, ("-flags:v", "+cgop", "-period", "1", "-qp", "31")),
    ("sd-video", "mp4", "24", 12, ("-color_primaries", "bt709", "-colorspace", "bt709", "-color_trc", "bt709")),
    ("pq", "mp4", "25", 12, ("-color_primaries", "bt2020", "-colorspace", "bt2020nc", "-color_trc", "smpte2084")),
    ("hlg", "vvc", "30", 12, ("-color_primaries", "bt2020", "-colorspace", "bt2020nc", "-color_trc", "arib-std-b67")),
    ("level", "mp4", "24000/1001", 12, ("-level", "4.1", "-tier", "main", "-vvenc-params", "level=4.1")),
    ("rate", "vvc", "25", 38, ("-b:v", "140k", "-maxrate", "240k")),
)
NEGATIVE = (
    ("interlace", ("-flags:v", "+ildct"), b"interlaced not supported"),
    ("bad-option", ("-vvenc-params", "notAnEncoderParameter=0"), b"Unknown vvenc option"),
    ("bad-level", ("-level", "invalid-vvc-level"), b"Invalid level_idc"),
    ("rc-file", ("-vvenc-params", "rcstatsfile=test.json"), b"not available"),
    ("rc-passes", ("-vvenc-params", "passes=2"), b"not available"),
    ("missing-rate", ("-b:v", "0", "-pass", "1"), b"A bitrate must be set"),
)


def check(stock, candidate, out):
    out.mkdir(parents=True, exist_ok=True)
    raw = out / "input.yuv"
    source(raw)
    builds = {"stock": stock, "checked": candidate}

    def positive(case):
        name, extension, rate, frames, options = case
        paths, observations = {}, {}
        for mode, build in builds.items():
            directory = out / name / mode
            directory.mkdir(parents=True, exist_ok=True)
            target = directory / ("output." + extension)
            encode(build, raw, frames, rate, options, target)
            paths[mode] = target
            observations[mode] = readback(build, target)
        if paths["stock"].read_bytes() != paths["checked"].read_bytes() or observations["stock"] != observations["checked"]:
            raise ValueError(f"{name}: encoded bytes, packet metadata, or decoded frames differ")
        probe, decoded = observations["checked"]
        actual = sum(row[:1].isdigit() for row in decoded.splitlines())
        if actual != frames:
            raise ValueError(f"{name}: encoded {actual} of {frames} pictures")
        return {"name": name, "frames": actual, "packets": len(probe["packets"]),
                "stream": probe["streams"][0], "encoded_bytes": paths["checked"].stat().st_size}

    def negative(case):
        name, options, expected = case
        status = []
        for mode, build in builds.items():
            directory = out / name / mode
            directory.mkdir(parents=True, exist_ok=True)
            status.append(encode(build, raw, 1, "25", options, directory / "invalid.vvc", expected))
        if status[0] != status[1]:
            raise ValueError(f"{name}: different encoder refusal codes {status}")
        return {"name": name, "exit": status[0], "diagnostic": expected.decode()}

    def two_pass():
        outputs, controls = {}, {}
        for mode, build in builds.items():
            directory = out / "two-pass" / mode
            directory.mkdir(parents=True, exist_ok=True)
            stats = Path(tempfile.mkdtemp(prefix="rate-", dir=directory)) / "stats"
            first, final = directory / "analysis.vvc", directory / "output.vvc"
            common = ("-b:v", "140k", "-passlogfile", str(stats))
            encode(build, raw, 48, "25", (*common, "-pass", "1"), first)
            if not any(stats.parent.iterdir()):
                raise ValueError(f"{mode}: VVenC didn't write two-pass statistics")
            encode(build, raw, 48, "25", (*common, "-pass", "2"), final)
            outputs[mode] = first.read_bytes(), final.read_bytes()
            controls[mode] = readback(build, final)
        if outputs["stock"] != outputs["checked"] or controls["stock"] != controls["checked"]:
            raise ValueError("two-pass VVenC outputs differ")
        frames = sum(row[:1].isdigit() for row in controls["checked"][1].splitlines())
        if frames != 48:
            raise ValueError(f"two-pass encoded {frames} pictures")
        return {"name": "two-pass", "frames": frames, "encoded_bytes": len(outputs["checked"][1])}

    def capped_quality():
        statuses, payloads, observations = [], [], []
        message = b"needs at least vvenc version >= 1.11.0"
        for mode, build in builds.items():
            directory = out / "capped-quality" / mode
            directory.mkdir(parents=True, exist_ok=True)
            target = directory / "output.vvc"
            statuses.append(encode(build, raw, 12, "25", ("-qpa", "1", "-b:v", "0", "-maxrate", "240k"),
                                   target, message, allow_success=True))
            if not statuses[-1]:
                payloads.append(target.read_bytes())
                observations.append(readback(build, target))
        if statuses[0] != statuses[1]:
            raise ValueError("the two adapters disagree on capped-quality support")
        if statuses[0]:
            return {"name": "capped-quality", "exit": statuses[0], "diagnostic": message.decode()}
        if payloads[0] != payloads[1] or observations[0] != observations[1]:
            raise ValueError("capped-quality VVenC outputs differ")
        frames = sum(line[:1].isdigit() for line in observations[1][1].splitlines())
        if frames != 12:
            raise ValueError(f"capped-quality encoded {frames} pictures")
        return {"name": "capped-quality", "frames": frames, "encoded_bytes": len(payloads[1])}

    with ThreadPoolExecutor() as pool:
        passes = pool.submit(two_pass)
        capped = pool.submit(capped_quality)
        encoded = list(pool.map(positive, POSITIVE))
        refused = list(pool.map(negative, NEGATIVE))
        encoded.append(passes.result())
        cap = capped.result()
        (refused if "exit" in cap else encoded).append(cap)
    summary = {"encoded": encoded, "refused": refused}
    (out / "results.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(f"{len(encoded)} matching streams, {sum(r['frames'] for r in encoded)} pictures, {len(refused)} matching refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    check(args.stock.resolve(), args.candidate.resolve(), args.out.resolve())
