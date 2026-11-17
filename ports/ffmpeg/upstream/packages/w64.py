"""Registered Sony Wave64 header, packet timestamps, aligned chunks and trailer."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package


HERE = Path(__file__).resolve().parents[2] / "w64"
INPUT = ("w64_guid", "w64_probe", "w64_riff_size", "w64_prefix_open", "w64_read_chunks")
WIRE = ("w64_mux_prefix", "w64_mux_marker", "w64_mux_extent", "w64_mux_fact", "w64_mux_pts", "w64_mux_samples")
OUTPUT = ("w64_mux_header", "w64_mux_trailer")


def reader(out, native, cc, runtime):
    files = HERE / "demux"
    out.mkdir(parents=True, exist_ok=True)
    for header in files.glob("*.h"):
        copyfile(header, out / header.name)
    prefix, chunks, summary = (files / (name + ".vive") for name in ("prefix", "dispatch", "summary"))
    return archive_exports(out, native, runtime, cc, "vive_w64.h", "libvive_w64.a",
                           [(files / "header.vive", INPUT[:3], ()),
                            (prefix, INPUT[3:4], (prefix,)), (chunks, INPUT[4:], (chunks, summary))])


def writer(out, native, cc, runtime):
    files = HERE / "mux"
    out.mkdir(parents=True, exist_ok=True)
    for header in files.glob("*.h"):
        copyfile(header, out / header.name)
    chunks = files / "chunks.vive"
    packet = files / "packet.vive"
    return archive_exports(out, native, runtime, cc, "vive_w64_mux.h", "libvive_w64_mux.a",
                           [(files / "wire.vive", WIRE, ()), (chunks, OUTPUT, (chunks,)),
                            (packet, ("w64_packet",), (packet,))])


packages = (Package("w64", "w64/demux/ffmpeg.patch", "libavformat/wavdec", INPUT, reader,
                    ("--enable-demuxer=w64,wav", "--enable-decoder=pcm_s16le")),
            Package("w64-mux", "w64/mux/ffmpeg.patch", "libavformat/wavenc", (WIRE[0], WIRE[1], *OUTPUT, "w64_packet"), writer,
                    ("--enable-muxer=w64,wav", "--enable-encoder=pcm_s16le"),
                    configured_roots=(("!CONFIG_LIBVIVE_WAV_MUX", WIRE[4]),)))
