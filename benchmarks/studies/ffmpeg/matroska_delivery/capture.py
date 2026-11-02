"""Capture bounded inputs and decoded samples from the original FFmpeg 8.1.1 experiment."""
import argparse
import io
import json
from pathlib import Path
import sys
import tarfile
import tempfile

PIN = "4756f796abbe321450298ee69317993814044aa2"
FFMPEG = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"


def collect(stock, work):
    here = Path(__file__).resolve().parent
    sys.path[:0] = [str(here), str(here.parents[3] / "ports/ffmpeg")]
    from retained.media import mixed, mux, packet_json, repack, run, strip_headers, wavpack

    original, _ = mux(stock, work)
    media = packet_json(stock / "ffprobe", original)
    selected = {0: {0, 1, 2, 3}, 1: {*range(4), *range(24, 28), *range(52, 56)}}
    for track in selected:
        packets = [p for p in media["packets"] if p["stream_index"] == track]
        for index, packet in enumerate(packets):
            if index not in selected[track]:
                media["packets"].remove(packet)
    files = {}
    for key, mode, maximum in (("xiph", 1, False), ("fixed", 2, False), ("ebml", 3, False), ("max256", 2, True)):
        files[key], _ = repack(original, media, work, mode, maximum)
    files["stripped"] = strip_headers(stock, files["ebml"], work / "stripped.mkv")

    def trim(source, name, seconds, pipe=False):
        path = work / (name + ".mkv")
        args = [stock / "ffmpeg", "-v", "error", "-y", "-i", source, "-t", seconds, "-map", "0", "-c",
                "copy", "-fflags", "+bitexact", "-write_crc32", "0", "-f", "matroska"]
        if pipe:
            path.write_bytes(run([*args, "pipe:1"]))
        else:
            run([*args, path])
        return path

    files["ordinary"] = trim(original, "ordinary", "0.26")
    file, pipe = mixed(stock, work)
    files["mixed-file"] = trim(file, "bounded-file", "1.1")
    files["mixed-pipe"] = trim(pipe, "bounded-pipe", "1.1", True)
    files["wavpack"], _ = wavpack(stock, files["mixed-file"], work)
    samples = [(work / ("track%d.s16" % i)).read_bytes() for i in range(2)]
    audio = (work / "input.s16").read_bytes()
    video = (work / "input.yuv").read_bytes()
    # The FLAC capture uses four frames from the beginning, middle and end of the original stream.
    flac = b"".join(samples[1][2 * start * 576:2 * (start + 4) * 576] for start in (0, 24, 52))
    result = {}
    contents = {}
    for name, path in files.items():
        row = packet_json(stock / "ffprobe", path)
        counts = [sum(p["stream_index"] == i for p in row["packets"]) for i in range(len(row["streams"]))]
        streams = []
        mixed_media = name.startswith("mixed-") or name == "wavpack"
        for i, stream in enumerate(row["streams"]):
            codec = stream["codec_name"]
            if codec in ("pcm_s16le", "flac", "wavpack"):
                encoder, fmt = "pcm_s16le", "s16le"
                reference = audio if mixed_media else samples[i]
                if not mixed_media and name != "ordinary" and i == 1:
                    reference = flac
            elif codec == "ffv1":
                encoder, fmt, reference = "rawvideo", "rawvideo", video
            else:
                encoder = codec
                fmt, cue = {
                    "subrip": ("srt", [b"00:00:00,150 --> 00:00:00,950", b"First subtitle"]),
                    "webvtt": ("webvtt", [b"00:00.300 --> 00:01.000", b"Caption one"]),
                }[codec]
                reference = None
            decoded = run([stock / "ffmpeg", "-v", "error", "-threads", "1", "-i", path,
                           "-map", f"0:{i}", "-threads", "1", "-c", encoder, "-f", fmt, "pipe:1"])
            if reference is None:
                if decoded.rstrip().splitlines()[-2:] != cue:
                    raise ValueError(f"{name}/{i} differs from the authored subtitle text or timing")
            elif not decoded or reference[:len(decoded)] != decoded:
                raise ValueError(f"{name}/{i} differs from the authored pixels or samples")
            if not mixed_media and name != "ordinary":
                expected_bytes = 4096 if i == 0 else len(flac)
                if len(decoded) != expected_bytes:
                    raise ValueError(f"{name}/{i} decoded {len(decoded)} bytes, expected {expected_bytes}")
            key = f"oracles/{name}-{i}.{fmt}"
            contents[key] = decoded
            streams.append({"codec": codec, "packets": counts[i], "encoder": encoder, "format": fmt,
                            "decoded_bytes": len(decoded), "oracle": key})
        result[name] = {"streams": streams, "input_bytes": path.stat().st_size,
                        "payload_bytes": sum(int(p["size"]) for p in row["packets"])}
        contents[name + ".mkv"] = path.read_bytes()
    manifest = {"port_revision": PIN, "ffmpeg_revision": FFMPEG, "fixtures": result}
    contents["manifest.json"] = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode()
    return contents


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True, help="matching FFmpeg 8.1.1 build")
    parser.add_argument("--out", type=Path, default=Path(__file__).with_name("fixtures.tar.xz"))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="mkv-capture-") as tmp:
        entries = collect(args.stock.resolve(), Path(tmp))
    with tarfile.open(args.out, "w:xz") as archive:
        for name, data in sorted(entries.items()):
            info = tarfile.TarInfo(name)
            info.size = len(data)
            archive.addfile(info, io.BytesIO(data))
    print(f"{len(entries)} fixture and oracle files, {args.out.stat().st_size} compressed bytes")


if __name__ == "__main__":
    main()
