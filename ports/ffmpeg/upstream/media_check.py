"""Compare complete, multi-component files produced by paired FFmpeg 8.1.1 builds."""

import argparse
import base64
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import shlex
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))
from fixtures import bench_input, chunks, compare_bytes, verify_reference
from flac_check import RFC_D1, signal
from flac_encode_check import streaminfo
from h264_idct_check import trace_binary
from h264_nal_check import pcm_fixture
from ima_check import handcrafted
from media_build import PACKAGES, PATCHES, configurable_features, registered, symbols
from png_check import KINDS, apng, png
from png_upstream_check import traced_exe as png_trace_binary
from qoi_upstream_check import link_line
from qtrle_check import check_movie, movie_frames, prove_dispatch
from reference import CACHE, RELEASE, REVISION, ROOT
from volume_check import model as fixed_volume
from y4m_check import planes

OUT = CACHE / "vive-media-suite"
BITEXACT = ["-fflags", "+bitexact", "-flags", "+bitexact", "-threads", "1"]
FIXED = "aformat=sample_fmts=s16,volume=1.5:precision=fixed:replaygain=drop"
STEREO = ["-f", "s16le", "-ar", "16000", "-ac", "2"]
PCM = ["-c:a", "pcm_s16le", "-f", "s16le"]
FFMPEG = ["-nostdin", "-y", "-v", "error", "-xerror", "-threads", "1"]

# Project-generated Constrained Baseline stream, under the repository license.
# Four 32×32 YUV420 frames use h264_idct_check.fixture's ramps at half size
# (split the luma pattern at x=16). Encode at 12 fps with libx264, baseline,
# CRF 32, threads=1:scenecut=0:keyint=6, and omit the encoder's SEI text.
RESIDUAL_CLIP = base64.b64decode(
    "AAAAAWdCwArZCWhAAAADAEAAAAYDxImSAAAAAWjLgZLIAAAAAWWIhBX3jiJHeYvUSAATxmHn"
    "CRbiisOHikYsiRbpcIIk4zCnw4yKq5YWQ4AAgBxwABAC8PkHDuOI+OIF+OIAD44gXwOSBL8H"
    "J/hDAPZB+sABA8Pw5VZIMS3row3J0Yk7R5ZtAmwoMSSNhqMpGPImMTiEOIBEO4OQbdMHH/Ac"
    "g2RMHEC/FA/FAAN/AAAAAUGaOCuWAAAAAUGaVA7lgAAAAAFBmmAl/q/6v+r/q+A=")


def ff(build, *args, data=None):
    return subprocess.check_output([build / "ffmpeg", *FFMPEG, *args], input=data)


def build_info(build, mode):
    banner = verify_reference(build / "ffmpeg")
    config = shlex.split(next(s.removeprefix("configuration: ") for s in banner if s.startswith("configuration: ")))
    enabled = {a.removeprefix("--enable-libvive-") for a in config if a.startswith("--enable-libvive-")}
    expected = set(configurable_features(PATCHES, PACKAGES)) if mode == "vive" else set()
    if (expected and not expected.issubset(enabled)) or (not expected and enabled):
        raise ValueError(f"{build} enables Vive integrations {sorted(enabled)}, expected {sorted(expected)}")
    probe = subprocess.check_output([build / "ffprobe", "-version"], text=True).splitlines()[0]
    if not probe.startswith(f"ffprobe version {RELEASE} "):
        raise ValueError(f"unexpected {build}/ffprobe: {probe}")
    manifest = json.loads((build.parent / "link/provider-delivery.json").read_text()) if mode == "vive" else None
    return {"ffmpeg": banner[0], "ffprobe": probe, "integrations": sorted(enabled),
            "profile": "checked" if "--disable-everything" in config else "builtin",
            "callback_imports": symbols(build, mode, manifest=manifest, jobs=os.cpu_count())}


def encode_files(builds, work, name, args, data=None):
    files = {mode: work / f"{mode}-{name}" for mode in builds}
    for mode, build in builds.items():
        ff(build, *args, *BITEXACT, files[mode], data=data)
    return files


def paired_files(builds, work, name, args, data=None):
    files = encode_files(builds, work, name, args, data)
    compare_bytes(name, files["vive"].read_bytes(), files["stock"].read_bytes())
    return files


def cross_decode(builds, files, want, output, *, input_args=()):
    for reader, build in builds.items():
        for writer, path in files.items():
            got = ff(build, *input_args, "-i", path, *output, "pipe:1")
            compare_bytes(f"{writer} {path.suffix} decoded by {reader}", got, want)


def probe_file(build, path):
    fields = ("stream=index,codec_name,codec_tag_string,sample_rate,channels,bits_per_raw_sample,"
              "width,height,pix_fmt,field_order,chroma_location,r_frame_rate,time_base,duration_ts,nb_frames:"
              "stream_disposition=:stream_tags=:packet=stream_index,pts,dts,duration,size")
    return json.loads(subprocess.check_output([build / "ffprobe", "-v", "error", "-show_streams", "-show_packets",
                                               "-show_entries", fields, "-of", "json", path]))


def probe_pair(builds, files):
    reports = {mode: probe_file(build, files[mode]) for mode, build in builds.items()}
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
            "checked": "4-bit IMA WAV decode, fixed S16 volume, S16 FLAC decode",
            "upstream": "WAVE demux and explicit level-5 FLAC encode (byte-identical control)"}


def volume_flac_encode(builds, work):
    frames, block, rate = 2069, 512, 16000
    pcm = signal("correlated", 2, frames, rate)
    expected = fixed_volume(pcm, 384)
    args = [*STEREO, "-i", "pipe:0", "-af", FIXED, "-c:a", "flac", "-sample_fmt", "s16",
            "-frame_size", str(block), "-f", "flac"]
    files = encode_files(builds, work, "default.flac", args, pcm)
    cross_decode(builds, files, expected, PCM, input_args=["-err_detect", "crccheck+explode"])
    info_by_mode, timings = {}, {}
    for mode, build in builds.items():
        info = streaminfo(files[mode].read_bytes())
        assert (info["rate"], info["channels"], info["bits"], info["samples"], info["md5"]) == (
            rate, 2, 16, frames, hashlib.md5(expected).hexdigest()), info
        assert (info["min_block"], info["max_block"]) == (block, block), info
        probe = probe_file(build, files[mode])
        stream, = probe["streams"]
        assert (stream["codec_name"], stream["time_base"], stream["duration_ts"]) == ("flac", f"1/{rate}", frames)
        check_timeline(probe, frames)
        sizes = [int(p["size"]) for p in probe["packets"]]
        assert (min(sizes), max(sizes)) == (info["min_bytes"], info["max_bytes"])
        assert [p["duration"] for p in probe["packets"]] == [block] * (frames // block) + [frames % block]
        info_by_mode[mode] = {"streaminfo": info, "packet_bytes": sizes, "file_bytes": files[mode].stat().st_size}
        timings[mode] = {"streams": probe["streams"], "packets": [{k: v for k, v in p.items() if k != "size"}
                                                               for p in probe["packets"]]}
    assert timings["stock"] == timings["vive"], timings

    # Both default and explicit compression use the checked sample unpacker.
    link = link_line(builds["vive"])
    obj, exe = work / "flac-refusal.o", work / "ffmpeg-flac-refusal"
    subprocess.run([link[0], "-std=c11", "-O2", "-I", builds["vive"].parent / "link/include", "-c", HERE / "flac_encode_refusal.c", "-o", obj], check=True)
    link.insert(1, str(obj))
    link[link.index("ffmpeg_g")] = str(exe)
    subprocess.run(link, cwd=builds["vive"], check=True)
    marker = f"refused Vive FLAC unpack ch=2 plane=0 samples={block} bits=16".encode()
    preset = ["-compression_level", "5"]
    exits = []
    for options in ([], preset):
        failed = subprocess.run([exe, *FFMPEG, *args, *options, *BITEXACT, "pipe:1"], input=pcm, capture_output=True)
        assert failed.returncode and marker in failed.stderr, failed.stderr
        exits.append(failed.returncode)
    control = ff(builds["stock"], *args, *preset, *BITEXACT, "pipe:1", data=pcm)
    actual = ff(builds["vive"], *args, *preset, *BITEXACT, "pipe:1", data=pcm)
    compare_bytes("explicit level-5 FLAC after fixed volume", actual, control)
    return {"gain_q8": 384, "frames_per_channel": frames, "pcm_bytes": len(expected), "encoders": info_by_mode,
            "timeline": timings["stock"], "files_byte_identical": files["stock"].read_bytes() == files["vive"].read_bytes(),
            "default_dispatch_probe": {"exit": exits[0], "explicit_level_5_exit": exits[1], "callback": marker.decode()}, "explicit_level_5_bytes": len(control),
            "checked": "fixed S16 volume, S16 stereo FLAC frame encoder, S16 FLAC frame decoder",
            "upstream": "audio filter scheduling, FLAC file mux/demux"}


def png_qoi(builds, work):
    w, h = 17, 11
    trace_dir = work / "png-trace"
    trace_dir.mkdir()
    traced = png_trace_binary(builds["vive"], trace_dir, False)
    results = {}
    for name, interlace, animated in (("png", False, False), ("adam7-png", True, False), ("adam7-apng", True, True)):
        if animated:
            encoded, pixels, rows = apng(w, h, offset=True, interlace=interlace)
        else:
            encoded, _, pixels, kinds = png(w, h, 6, 8, interlace, 3, seed=12)
            rows = len(kinds)
        source = work / (name + (".apng" if animated else ".png"))
        source.write_bytes(encoded)
        args = ["-f", "apng" if animated else "image2", "-c:v", "apng" if animated else "png", "-nofind_stream_info",
                "-i", source, "-map", "0:v:0", "-fps_mode", "passthrough", "-pix_fmt", "rgba", "-c:v", "qoi", "-f", "image2"]
        count = 2 if animated else 1
        for mode, build in builds.items():
            ff(build, *args, *BITEXACT, work / f"{name}-{mode}-%02d.qoi")
        trace_run = subprocess.run([traced, *FFMPEG, *args, *BITEXACT, work / f"{name}-trace-%02d.qoi"],
                                   capture_output=True, check=True, env={**os.environ, "VIVE_PNG_TRACE": "1"})
        for mode in (*builds, "trace"):
            assert len(list(work.glob(f"{name}-{mode}-*.qoi"))) == count
        route = "adam7" if interlace else "row"
        trace = [line.split() for line in trace_run.stderr.decode().splitlines() if line.startswith("VIVE-PNG-ROW ")]
        assert len(trace) == rows and all(fields[1] == route and int(fields[3]) == 4 for fields in trace), trace
        filters = Counter(int(fields[2]) for fields in trace)
        assert set(filters) == set(range(5)), filters
        if not animated:
            assert [int(fields[2]) for fields in trace] == kinds
        frame_bytes = w * h * 4
        assert len(pixels) == count * frame_bytes
        qoi_sizes = []
        for i in range(count):
            files = {mode: work / f"{name}-{mode}-{i+1:02d}.qoi" for mode in builds}
            stock = files["stock"].read_bytes()
            compare_bytes(f"{name} frame {i} QOI", files["vive"].read_bytes(), stock)
            compare_bytes(f"{name} frame {i} traced QOI", (work / f"{name}-trace-{i+1:02d}.qoi").read_bytes(), stock)
            cross_decode(builds, files, pixels[i*frame_bytes:(i+1)*frame_bytes], ["-pix_fmt", "rgba", "-f", "rawvideo"],
                         input_args=["-f", "image2pipe", "-c:v", "qoi"])
            qoi_sizes.append(len(stock))
        result = {"source_bytes": len(encoded), "size": [w, h], "frames": count, "rgba_bytes": len(pixels),
                  "qoi_bytes": qoi_sizes, "callback": route, "rows": rows, "rows_by_filter": {KINDS[k]: filters[k] for k in range(5)}}
        if animated:
            probe = probe_pair(builds, dict.fromkeys(builds, source))
            assert probe["streams"][0]["time_base"] == "1/100000"
            assert [(p["pts"], p["dts"], p["duration"]) for p in probe["packets"]] == [(0, 0, 10000), (10000, 10000, 10000)]
            result["input_probe"] = probe
        results[name] = result
    return {"fixtures": results, "checked": "ordinary and Adam7 PNG/APNG row unfilters, QOI encoding and decoding",
            "upstream": "PNG parsing, zlib inflate, Adam7 scatter, APNG composition and image2 mux/demux"}


def residual_y4m(builds, work):
    seed = work / "residual.h264"
    seed.write_bytes(RESIDUAL_CLIP)
    pictures = {}
    for mode, build in builds.items():
        info = json.loads(subprocess.check_output([build / "ffprobe", "-v", "error", "-show_entries",
                          "stream=profile,pix_fmt:frame=pict_type", "-of", "json", seed]))
        assert info["streams"] == [{"profile": "Constrained Baseline", "pix_fmt": "yuv420p"}], info
        pictures[mode] = [frame["pict_type"] for frame in info["frames"]]
    assert pictures["stock"] == pictures["vive"] == ["I", "P", "P", "P"]
    # Give the raw Annex B input an explicit timestamp for each decoded picture.
    video_in = ["-r", "12", "-f", "h264", "-i", seed]
    yuv = ["-fps_mode", "passthrough", "-pix_fmt", "yuv420p", "-f", "rawvideo"]
    expected = ff(builds["stock"], *video_in, *yuv, "pipe:1")
    assert len(expected) == 4 * 32 * 32 * 3 // 2
    args = [*video_in, "-fps_mode", "passthrough", "-pix_fmt", "yuv420p",
            "-chroma_sample_location", "left", "-f", "yuv4mpegpipe"]
    files = paired_files(builds, work, "residual.y4m", args)
    cross_decode(builds, files, expected, yuv, input_args=["-f", "yuv4mpegpipe"])
    timing = probe_pair(builds, files)
    stream, = timing["streams"]
    assert (stream["width"], stream["height"], stream["time_base"]) == (32, 32, "1/12"), stream
    check_timeline(timing, 4)

    # Private relink of this hybrid binary records calls on the very same pipeline.
    traced = trace_binary(work, builds["vive"], os.environ.get("CC", "cc"))
    capture = work / "residual.trace"
    traced_y4m = subprocess.check_output([traced, *FFMPEG, *args, *BITEXACT, "pipe:1"],
                                         env={**os.environ, "VIVE_IDCT_CAPTURE_FILE": str(capture)})
    compare_bytes("instrumented residual decode + Y4M", traced_y4m, files["stock"].read_bytes())
    if not capture.is_file():
        raise AssertionError("the hybrid H.264-to-Y4M pipeline did not call either checked IDCT")
    full = dc_only = ac = 0
    for dc, _, before, _ in struct.iter_unpack("<Bi48s48s", capture.read_bytes()):
        full += dc == 0
        dc_only += dc == 1
        ac += dc == 0 and any(struct.unpack_from("<16h", before, 16)[1:])
    assert full and dc_only and ac, (full, dc_only, ac)
    return {"input_bytes": len(RESIDUAL_CLIP), "pictures": pictures["stock"], "decoded_yuv_bytes": len(expected),
            "container_bytes": len(traced_y4m), "probe": timing,
            "traced_calls": {"full": full, "dc_only": dc_only, "full_with_nonzero_ac": ac},
            "checked": "NAL extraction, 8-bit 4×4 full and DC-only IDCT, progressive I420 Y4M mux/demux",
            "upstream": "H.264 prediction, remaining reconstruction and FFmpeg scheduling"}


def builtin_mp4(builds, work, profile):
    needs = {"encoders": ("mpeg4", "aac"), "decoders": ("mpeg4", "aac"), "muxers": ("mp4",), "demuxers": ("mov",)}
    missing = {}
    for mode, build in builds.items():
        inventory = registered(build / "ffmpeg")
        missing[mode] = []
        for kind, names in needs.items():
            available = {alias for entry in inventory[kind] for alias in entry.split(",")}
            missing[mode].extend(f"{kind}/{name}" for name in names if name not in available)
    if missing["stock"] != missing["vive"]:
        raise AssertionError(f"upstream MP4 registrations differ: {missing}")
    if missing["stock"]:
        if profile == "builtin":
            raise AssertionError(f"builtin profile lacks upstream MP4 components: {missing}")
        return {"status": "not available in checked profile", "missing": missing["stock"]}

    width, height, frames, rate = 64, 48, 12, 48000
    raw_video, raw_audio = work / "source.yuv", work / "source.s16"
    raw_video.write_bytes(b"".join(planes(width, height, i) for i in range(frames)))
    raw_audio.write_bytes(signal("tones", 2, rate, rate))
    args = ["-f", "rawvideo", "-s", f"{width}x{height}", "-pix_fmt", "yuv420p", "-framerate", "12", "-i", raw_video,
            "-f", "s16le", "-ar", str(rate), "-ac", "2", "-i", raw_audio, "-map", "0:v", "-map", "1:a",
            "-c:v", "mpeg4", "-q:v", "3", "-bf", "2", "-g", "6", "-c:a", "aac", "-b:a", "128k", "-f", "mp4"]
    files = paired_files(builds, work, "builtin.mp4", args)
    yuv = ["-map", "0:v:0", "-fps_mode", "passthrough", "-pix_fmt", "yuv420p", "-f", "rawvideo"]
    wave = ["-map", "0:a:0", *PCM]
    # Both codecs are lossy; the paired stock decoder supplies the byte oracle.
    decoded_video = ff(builds["stock"], "-i", files["stock"], *yuv, "pipe:1")
    decoded_audio = ff(builds["stock"], "-i", files["stock"], *wave, "pipe:1")
    assert len(decoded_video) == width * height * 3 // 2 * frames
    assert rate * 4 <= len(decoded_audio) < (rate + 1024) * 4
    cross_decode(builds, files, decoded_video, yuv)
    cross_decode(builds, files, decoded_audio, wave)
    timing = probe_pair(builds, files)
    v, a = timing["streams"]
    assert (v["codec_name"], v["width"], v["height"], int(v["nb_frames"])) == ("mpeg4", width, height, frames)
    assert (a["codec_name"], a["channels"], int(a["sample_rate"]), a["duration_ts"]) == ("aac", 2, rate, rate)
    reordered = sum(p["pts"] != p["dts"] for p in timing["packets"] if p["stream_index"] == v["index"])
    assert reordered, "MPEG-4 fixture did not exercise reordered video timestamps"
    return {"status": "passed", "file_bytes": files["stock"].stat().st_size, "probe": timing, "reordered_video_packets": reordered,
            "decoded_video_bytes": len(decoded_video), "decoded_audio_bytes": len(decoded_audio),
            "upstream": "MPEG-4 Part 2 and AAC encoders/decoders, MP4 mux/demux; no Vive callback selected"}


def qtrle_png(builds, work):
    width, height = 37, 11
    history, movie = check_movie(builds["stock"], builds["vive"], work, width, height)
    expected = b"".join(movie_frames(width, height))
    images = {}
    for mode, build in builds.items():
        pattern = work / f"{mode}-animation-%02d.png"
        ff(build, "-i", movie, "-fps_mode", "passthrough", "-pix_fmt", "rgb24",
           "-c:v", "png", "-pred", "paeth", *BITEXACT, "-f", "image2", pattern)
        frames = sorted(work.glob(f"{mode}-animation-*.png"))
        assert len(frames) == history["frames"]
        images[mode] = [p.read_bytes() for p in frames]
        for reader, other in builds.items():
            decoded = ff(other, "-f", "image2", "-framerate", "11", "-i", pattern, "-fps_mode", "passthrough",
                         "-pix_fmt", "rgb24", "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1")
            compare_bytes(f"{mode} QTRLE/PNG sequence via {reader}", decoded, expected)
    for i, (stock, vive) in enumerate(zip(images["stock"], images["vive"])):
        compare_bytes(f"QTRLE/PNG frame {i}", vive, stock)
    prove_dispatch(builds["vive"], work, movie)
    return {"movie": history, "cross_read_rgb_bytes": len(expected), "encoded_png_bytes": sum(map(len, images["stock"])),
            "registered_refusal_emitted_no_frame": True,
            "checked": "RGB24 QTRLE key/delta/duplicate decode and PNG scanline reconstruction",
            "upstream": "MOV mux/demux, QTRLE and PNG encoders, and zlib inflation"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock-build", type=Path, default=OUT / "stock")
    parser.add_argument("--vive-build", type=Path, default=OUT / "vive")
    parser.add_argument("--vive-revision", help="source commit used to build the checked callbacks (not inferred from the working tree)")
    parser.add_argument("--driver-revision", help="commit of the acceptance driver used for this run")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    builds = {"stock": args.stock_build.resolve(), "vive": args.vive_build.resolve()}
    info = {mode: build_info(build, mode) for mode, build in builds.items()}
    profile = info["stock"]["profile"]
    if profile != info["vive"]["profile"]:
        raise ValueError("stock and hybrid configure profiles differ")
    revisions = {name: subprocess.check_output(["git", "rev-parse", "--verify", "--end-of-options", ref + "^{commit}"],
                                               cwd=ROOT, text=True).strip() if ref else None
                 for name, ref in (("vive_revision", args.vive_revision), ("driver_revision", args.driver_revision))}
    with TemporaryDirectory(prefix="vive-media-acceptance-") as tmp:
        work = Path(tmp)
        cases = {"flac_volume_g711_wave": flac_volume_g711(builds, work), "pcm24_mov": pcm24_mov(builds, work),
                 "h264_y4m_qoi": video(builds, work), "ima_volume_flac": ima_flac(builds, work),
                 "h264_4x4_idct_y4m": residual_y4m(builds, work), "builtin_mpeg4_aac_mp4": builtin_mp4(builds, work, profile),
                 "png_apng_qoi": png_qoi(builds, work), "volume_default_flac": volume_flac_encode(builds, work),
                 "qtrle_mov_png_sequence": qtrle_png(builds, work)}
    report = {"ffmpeg_release": RELEASE, "pinned_ffmpeg_revision": REVISION, **revisions,
              "profile": profile, "builds": info, "cases": cases,
              "checks": ["whole WAVE, MOV, Y4M, QOI and explicit-level FLAC outputs compared byte-for-byte",
                         "both binaries decoded both outputs to the expected PCM or pixels",
                         "ordinary and Adam7 PNG/APNG inputs reached the checked unfilters during QOI encoding",
                         "thirteen RGB24 QuickTime Animation frames survived MOV-to-PNG and both readers, including deltas and duplicates",
                         "default FLAC compared by decoded PCM, packet timing and STREAMINFO, with frame sizes validated per file",
                         "ffprobe stream details and per-packet timing matched on WAVE, MOV, Y4M and FLAC"]}
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Paired {profile} FFmpeg pipelines passed, including H.264 NAL/IDCT/Y4M, PNG/APNG/QOI, QTRLE/PNG and default FLAC. "
          f"Upstream MPEG-4/AAC MP4: {cases['builtin_mpeg4_aac_mp4']['status']}.")


if __name__ == "__main__":
    main()
