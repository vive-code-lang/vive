"""Compare complete, multi-component files produced by paired FFmpeg 8.1.1 builds."""

import argparse
import json
from pathlib import Path
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from fixtures import bench_input, chunks, compare_bytes, verify_reference
from flac_check import RFC_D1
from h264_nal_check import pcm_fixture
from ima_check import handcrafted
from media_build import PATCHES, symbols
from reference import CACHE, RELEASE, REVISION
from volume_check import model as fixed_volume

OUT = CACHE / "vive-media-suite"
BITEXACT = ["-fflags", "+bitexact", "-flags", "+bitexact", "-threads", "1"]
FIXED = "aformat=sample_fmts=s16,volume=1.5:precision=fixed:replaygain=drop"
STEREO = ["-f", "s16le", "-ar", "16000", "-ac", "2"]
PCM = ["-c:a", "pcm_s16le", "-f", "s16le"]
FFMPEG = ["-nostdin", "-y", "-v", "error", "-xerror", "-threads", "1"]


def ff(build, *args, data=None):
    return subprocess.check_output([build / "ffmpeg", *FFMPEG, *args], input=data)


def build_info(build, mode):
    banner = verify_reference(build / "ffmpeg")
    config = shlex.split(next(s.removeprefix("configuration: ") for s in banner if s.startswith("configuration: ")))
    enabled = {a.removeprefix("--enable-libvive-") for a in config if a.startswith("--enable-libvive-")}
    expected = set(PATCHES) if mode == "vive" else set()
    if (expected and not expected.issubset(enabled)) or (not expected and enabled):
        raise ValueError(f"{build} enables Vive integrations {sorted(enabled)}, expected {sorted(expected)}")
    probe = subprocess.check_output([build / "ffprobe", "-version"], text=True).splitlines()[0]
    if not probe.startswith(f"ffprobe version {RELEASE} "):
        raise ValueError(f"unexpected {build}/ffprobe: {probe}")
    return {"ffmpeg": banner[0], "ffprobe": probe, "integrations": sorted(enabled),
            "callback_imports": symbols(build, mode)}


def paired_files(builds, work, name, args, data=None):
    files = {mode: work / f"{mode}-{name}" for mode in builds}
    for mode, build in builds.items():
        ff(build, *args, *BITEXACT, files[mode], data=data)
    compare_bytes(name, files["vive"].read_bytes(), files["stock"].read_bytes())
    return files


def cross_decode(builds, files, want, output, *, input_args=()):
    for reader, build in builds.items():
        for writer, path in files.items():
            got = ff(build, *input_args, "-i", path, *output, "pipe:1")
            compare_bytes(f"{writer} {path.suffix} decoded by {reader}", got, want)


def probe_pair(builds, files):
    fields = ("stream=codec_name,codec_tag_string,sample_rate,channels,bits_per_raw_sample,"
              "width,height,pix_fmt,field_order,chroma_location,r_frame_rate,time_base,duration_ts:"
              "stream_disposition=:stream_tags=:packet=pts,dts,duration,size")
    reports = {mode: json.loads(subprocess.check_output(
        [build / "ffprobe", "-v", "error", "-show_streams", "-show_packets",
         "-show_entries", fields, "-of", "json", files[mode]])) for mode, build in builds.items()}
    if reports["stock"] != reports["vive"]:
        raise AssertionError(f"{files['stock'].name}: stream metadata or packet timing differs: {reports}")
    return reports["stock"]


def check_timeline(probe, total):
    cursor = 0
    for packet in probe["packets"]:
        assert packet["pts"] == packet["dts"] == cursor and packet["duration"] > 0, packet
        cursor += packet["duration"]
    assert cursor == total, (cursor, total)


def flac_volume_g711(builds, work):
    frames, rate = 8193, 16000
    pcm = bench_input("s16le", frames * 2)
    scaled = fixed_volume(pcm, 384)
    flac = work / "input.flac"
    ff(builds["stock"], *STEREO, "-i", "pipe:0", "-c:a", "flac", "-sample_fmt", "s16",
       "-compression_level", "5", *BITEXACT, flac, data=pcm)
    for mode, build in builds.items():
        compare_bytes(f"{mode} FLAC decode", ff(build, "-i", flac, *PCM, "pipe:1"), pcm)
        compare_bytes(f"{mode} fixed gain", ff(build, "-i", flac, "-af", FIXED, *PCM, "pipe:1"), scaled)
    reports = {}
    for law in ("alaw", "mulaw"):
        codec = "pcm_" + law
        files = paired_files(builds, work, law + ".wav", ["-i", flac, "-af", FIXED, "-c:a", codec, "-f", "wav"])
        # Use Python's fixed-point result to construct an independent reference path.
        expected = ff(builds["stock"], *STEREO, "-i", "pipe:0", "-c:a", codec, "-f", law, "pipe:1", data=scaled)
        payload = dict(chunks(files["vive"].read_bytes()))[b"data"]
        compare_bytes(law + " WAVE payload", payload, expected)
        want = ff(builds["stock"], "-f", law, "-ar", str(rate), "-ac", "2", "-i", "pipe:0", *PCM, "pipe:1", data=expected)
        cross_decode(builds, files, want, PCM)
        probe = probe_pair(builds, files)
        stream, = probe["streams"]
        assert stream["codec_name"] == codec and stream["duration_ts"] == frames and stream["time_base"] == f"1/{rate}"
        check_timeline(probe, frames)
        reports[law] = {"container_bytes": files["stock"].stat().st_size, "decoded_pcm_bytes": len(want), "probe": probe}
    corrupt = work / "crc-error.flac"
    corrupt.write_bytes(RFC_D1[:-1] + bytes([RFC_D1[-1] ^ 1]))
    refused = {}
    for mode, build in builds.items():
        result = subprocess.run([build / "ffmpeg", *FFMPEG, "-err_detect", "crccheck+explode", "-i", corrupt,
                                 "-af", FIXED, "-c:a", "pcm_mulaw", "-f", "mulaw", "pipe:1"], capture_output=True)
        assert result.returncode and not result.stdout, (mode, result.returncode, result.stderr)
        refused[mode] = result.returncode
    return {"input_flac_bytes": flac.stat().st_size, "frames_per_channel": frames, "gain_q8": 384,
            "formats": reports, "bad_crc_exit_codes": refused,
            "upstream": "FLAC fixture encoder, WAVE demux/mux and AVFilter scheduling",
            "checked": "S16 FLAC decoder, fixed S16 volume, G.711 encoders and decoders"}


def pcm24_mov(builds, work):
    frames = 2053
    boundaries = [0, 0xffffffff, 0x800000ff, 0x7fffff01, 0x000001fe]
    words = [*boundaries, *((i * 2654435761 + 17) & 0xffffffff for i in range(frames * 2 - len(boundaries)))]
    raw = b"".join(n.to_bytes(4, "little") for n in words)
    packed = b"".join((n >> 8).to_bytes(3, "big") for n in words)
    aligned = b"".join((n & ~255).to_bytes(4, "little") for n in words)
    files = paired_files(builds, work, "packed.mov", ["-f", "s32le", "-ar", "48000", "-ac", "2",
                         "-i", "pipe:0", "-c:a", "pcm_s24be", "-f", "mov"], raw)
    cross_decode(builds, files, packed, ["-c:a", "copy", "-f", "s24be"])
    cross_decode(builds, files, aligned, ["-c:a", "pcm_s32le", "-f", "s32le"])
    probe = probe_pair(builds, files)
    stream, = probe["streams"]
    assert stream["codec_name"] == "pcm_s24be" and stream["time_base"] == "1/48000" and stream["duration_ts"] == frames
    check_timeline(probe, frames)
    return {"packed_bytes": len(packed), "decoded_bytes": len(aligned), "probe": probe,
            "checked": "S24BE encoder and decoder", "upstream": "MOV container and S32LE transport"}


def video(builds, work):
    source, pixels = pcm_fixture()
    seed = work / "three-idr.h264"
    seed.write_bytes(source)
    video_in = ["-f", "h264", "-framerate", "25", "-i", seed]
    yuv = ["-fps_mode", "passthrough", "-pix_fmt", "yuv420p", "-f", "rawvideo"]
    for mode, build in builds.items():
        compare_bytes(f"{mode} known H.264 planes", ff(build, *video_in, *yuv, "pipe:1"), pixels)
    files = paired_files(builds, work, "decoded.y4m", [*video_in, "-fps_mode", "passthrough", "-pix_fmt", "yuv420p",
                         "-chroma_sample_location", "left", "-f", "yuv4mpegpipe"])
    cross_decode(builds, files, pixels, yuv, input_args=["-f", "yuv4mpegpipe"])
    timing = probe_pair(builds, files)
    stream, = timing["streams"]
    assert (stream["width"], stream["height"], stream["pix_fmt"], stream["time_base"], stream["field_order"],
            stream["chroma_location"]) == (16, 16, "yuv420p", "1/25", "progressive", "left")
    assert [(p["pts"], p["dts"], p["duration"], int(p["size"])) for p in timing["packets"]] == [
        (i, i, 1, 384) for i in range(3)]

    rgba = ["-vf", "scale=in_range=limited:out_range=full,format=rgba", "-frames:v", "1"]
    first = ff(builds["stock"], "-f", "rawvideo", "-pix_fmt", "yuv420p", "-s", "16x16", "-i", "pipe:0",
               *rgba, "-f", "rawvideo", "pipe:1", data=pixels[:384])
    images = paired_files(builds, work, "first.qoi", [*video_in, *rgba, "-c:v", "qoi", "-f", "image2pipe"])
    cross_decode(builds, images, first, ["-frames:v", "1", "-pix_fmt", "rgba", "-f", "rawvideo"],
                 input_args=["-f", "image2pipe", "-c:v", "qoi"])
    return {"input_h264_bytes": len(source), "frames": 3, "y4m_bytes": files["stock"].stat().st_size,
            "yuv_bytes": len(pixels), "y4m_probe": timing,
            "qoi_bytes": images["stock"].stat().st_size, "rgba_bytes": len(first),
            "checked": "H.264 NAL extraction, progressive 8-bit I420 Y4M mux/demux, QOI encode/decode",
            "upstream": "H.264 picture reconstruction, YUV/RGBA color conversion, image2pipe container"}


def ima_flac(builds, work):
    wav, length = handcrafted(4, 2, blocks=9)
    seed = work / "ima4.wav"
    seed.write_bytes(wav)
    pcm = ff(builds["stock"], "-i", seed, *PCM, "pipe:1")
    assert len(pcm) == length
    compare_bytes("Vive IMA decoded samples", ff(builds["vive"], "-i", seed, *PCM, "pipe:1"), pcm)
    files = paired_files(builds, work, "ima-gain.flac", ["-i", seed, "-af", FIXED, "-c:a", "flac", "-sample_fmt", "s16",
                         "-compression_level", "5", "-f", "flac"])
    scaled = fixed_volume(pcm, 384)
    cross_decode(builds, files, scaled, PCM)
    probe = probe_pair(builds, files)
    check_timeline(probe, length // 4)
    return {"source_pcm_bytes": length, "flac_bytes": files["stock"].stat().st_size, "probe": probe,
            "checked": "4-bit IMA WAV decode, fixed S16 volume, S16 FLAC decode", "upstream": "WAVE demux and FLAC encode"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock-build", type=Path, default=OUT / "stock")
    parser.add_argument("--vive-build", type=Path, default=OUT / "vive")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    builds = {"stock": args.stock_build.resolve(), "vive": args.vive_build.resolve()}
    info = {mode: build_info(build, mode) for mode, build in builds.items()}
    with TemporaryDirectory(prefix="vive-media-acceptance-") as tmp:
        work = Path(tmp)
        cases = {"flac_volume_g711_wave": flac_volume_g711(builds, work), "pcm24_mov": pcm24_mov(builds, work),
                 "h264_y4m_qoi": video(builds, work), "ima_volume_flac": ima_flac(builds, work)}
    report = {"ffmpeg_release": RELEASE, "pinned_ffmpeg_revision": REVISION, "builds": info, "cases": cases,
              "checks": ["whole WAVE, MOV, Y4M, QOI and FLAC outputs compared byte-for-byte",
                         "both binaries decoded both outputs to the expected PCM or pixels",
                         "ffprobe stream details and per-packet timing matched on WAVE, MOV, Y4M and FLAC"]}
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    print("Paired FFmpeg pipelines passed for FLAC/volume/G.711/WAVE, S24BE/MOV, H.264/Y4M/QOI and IMA/volume/FLAC.")


if __name__ == "__main__":
    main()
