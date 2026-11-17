"""Compare native color/HDR callbacks and two-stage public video remuxes with pinned FFmpeg."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SAMPLES = ("mkv/hdr10tags-both.mkv", "mxf/Meridian-Apple_ProResProxy-HDR10.mxf", "mov/amve.mov")
ENTRIES = "stream=codec_name,color_range,color_space,color_transfer,color_primaries,chroma_location:stream_side_data_list"


def callbacks(stock, vive):
    outputs = []
    for build in (stock, vive):
        subprocess.run(["make", "-j4", "-f", "Makefile", "-f", HERE / "probe.mk", "video-hdr-probe"],
                       cwd=build, check=True)
        outputs.append(subprocess.check_output([build / "video-hdr-probe"]).splitlines())
    for a, b in zip(*outputs, strict=True):
        if a != b:
            raise AssertionError(f"stock {a!r}\nSurface {b!r}")
    for unit, root in (("mov", "mov_hdr_read"), ("movenc", "mov_hdr_write"),
                       ("matroskadec", "mkv_hdr_read"), ("matroskaenc", "mkv_hdr_write")):
        symbols = subprocess.check_output(["nm", "-u", vive / f"libavformat/{unit}.o"], text=True)
        if "vive_" + root not in symbols:
            raise AssertionError(f"{unit} has no registered {root} worker")
    return Counter(row[:2].decode() for row in outputs[0] if row[:2] in (b"mr", b"mw", b"kr", b"kw"))


def media(stock, vive, samples, directory):
    results = {}
    for name in SAMPLES:
        # ProRes has a MOV sample entry. The pinned MP4 muxer rejects it.
        iso = "mov" if name.startswith("mxf/") else "mp4"
        ambient = name == "mov/amve.mov"
        routes = (("mov", "mp4"), ("mp4", "mov")) if ambient else (("mov", "matroska"), ("matroska", iso))
        expected = "Ambient viewing environment" if ambient else "Mastering display metadata"
        for formats in routes:
            results_for_build = []
            for build in (stock, vive):
                stages = []
                source = samples / name
                for i, fmt in enumerate(formats):
                    image = directory / f"{build.name}-{i}.{fmt}"
                    subprocess.run([build / "ffmpeg", "-nostdin", "-v", "error", "-y", "-i", source,
                                    "-map", "0:v:0", "-c", "copy", "-map_metadata", "-1", "-fflags", "+bitexact",
                                    "-strict", "unofficial", "-f", fmt, image], check=True)
                    meta = subprocess.check_output([build / "ffprobe", "-v", "error", "-show_entries", ENTRIES,
                                                    "-select_streams", "v:0", "-of", "json", image])
                    crc = subprocess.check_output([build / "ffmpeg", "-v", "error", "-nostdin", "-xerror", "-i", image,
                                                   "-map", "0:v:0", "-f", "framecrc", "-"])
                    stages.append((image.read_bytes(), meta, crc))
                    source = image
                results_for_build.append(stages)
            for i, (original, checked) in enumerate(zip(*results_for_build, strict=True)):
                if original != checked:
                    raise AssertionError(f"{name} → {formats[:i+1]}")
                image, meta, crc = checked
                metadata = json.loads(meta)["streams"][0]
                side = [item["side_data_type"] for item in metadata.get("side_data_list", [])]
                frames = sum(row.startswith(b"0,") for row in crc.splitlines())
                if not frames or expected not in side:
                    raise AssertionError(f"{name} → {formats[:i+1]}: missing {expected} or decoded video")
                results[" → ".join((name, *formats[:i+1]))] = {"bytes": len(image), "frames": frames, "side_data": side}
    return results


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("vive", type=Path)
    p.add_argument("--samples", type=Path)
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    stock, vive = args.stock.resolve(), args.vive.resolve()
    result = {"callbacks": callbacks(stock, vive)}
    if args.samples:
        with TemporaryDirectory() as temp:
            result["native_roundtrips"] = media(stock, vive, args.samples, Path(temp))
    print(json.dumps(result))
    if args.report:
        args.report.write_text(json.dumps(result, indent=2) + "\n")
