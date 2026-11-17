"""Compare spherical writer callbacks and public container round-trips against FFmpeg 8.1.1."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
STREAMS = ("mov/spherical.mov", "mkv/spherical.mkv", "hevc/multiview.mov", "mov/displaymatrix.mov")


def callbacks(stock, vive):
    observed = []
    for build in (stock, vive):
        subprocess.run(["make", "-j3", "-f", "Makefile", "-f", HERE / "probe.mk", "sphere-mux-probe"],
                       cwd=build, check=True)
        observed.append(subprocess.check_output([build / "sphere-mux-probe"]).splitlines())
    for a, b in zip(*observed, strict=True):
        if a != b:
            raise AssertionError(f"stock {a!r}\nSurface {b!r}")
    for unit, roots in (("movenc", ("mov_mux_sv3d", "mov_mux_vexu", "mov_mux_projection_tag")),
                        ("matroskaenc", ("mkv_mux_projection",))):
        imports = subprocess.check_output(["nm", "-u", vive / f"libavformat/{unit}.o"], text=True)
        for root in roots:
            if "vive_" + root not in imports:
                raise AssertionError(f"{unit} does not import {root}")
    return Counter(row.split()[0].decode() for row in observed[0])


def roundtrips(stock, vive, samples, directory):
    results = {}
    for sample in STREAMS:
        for fmt in ("mov", "mp4", "matroska"):
            images, streams, frames = [], [], []
            # The upstream display-matrix sample is cut mid-packet. FATE remuxes
            # its first five video packets, which decode cleanly.
            clip = ["-frames:v", "5"] if sample == "mov/displaymatrix.mov" else []
            for build in (stock, vive):
                out = directory / f"{build.name}.{fmt}"
                subprocess.run([build / "ffmpeg", "-nostdin", "-y", "-loglevel", "error", "-i", samples / sample,
                                "-map", "0:v:0", "-c", "copy", *clip, "-map_metadata", "-1", "-fflags", "+bitexact",
                                "-strict", "unofficial", "-f", fmt, out], check=True)
                images.append(out.read_bytes())
                streams.append(subprocess.check_output([build / "ffprobe", "-v", "error", "-show_entries",
                                                        "stream_side_data_list", "-of", "json", out]))
                frames.append(subprocess.check_output([build / "ffmpeg", "-nostdin", "-v", "error", "-xerror", "-i", out,
                                                       "-map", "0:v:0", "-f", "framecrc", "-"]))
            if images[0] != images[1] or streams[0] != streams[1] or frames[0] != frames[1]:
                raise AssertionError(f"{sample} → {fmt}: output, metadata or decoded frames differ")
            labels = [data["side_data_type"] for stream in json.loads(streams[0])["streams"]
                      for data in stream.get("side_data_list", [])]
            count = sum(row.startswith(b"0,") for row in frames[0].splitlines())
            if not count:
                raise AssertionError(f"{sample} → {fmt}: no decoded frames")
            results[f"{sample} → {fmt}"] = {
                "bytes": len(images[0]), "frames": count,
                "side_data": labels,
            }
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("vive", type=Path)
    parser.add_argument("--samples", type=Path)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    stock, vive = args.stock.resolve(), args.vive.resolve()
    report = {"callbacks": callbacks(stock, vive)}
    if args.samples:
        with TemporaryDirectory() as scratch:
            report["roundtrips"] = roundtrips(stock, vive, args.samples.resolve(), Path(scratch))
    print(json.dumps(report))
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + "\n")
