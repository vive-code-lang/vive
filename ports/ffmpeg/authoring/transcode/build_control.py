"""Relink the public video command with the independently authored C driver."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent

# Original link order from the 73f88470 raw-decoder build. G.711 comes from its
# archive, and the independent C submission supplies the transcode entry point.
CONTROL_OBJECTS = (
    "decode_ima_wav_block", "decode_s24be", "encode_s24be",
    "flac_encode_frame", "flac_frame", "flac_output_header", "flac_stream_info", "flac_total_samples",
    "ima_wav_pcm_bytes", "md5_final", "md5_init", "md5_update",
    "png_file_collect", "png_file_header", "png_file_plan", "png_file_render",
    "qoi_decode", "qoi_encode", "qoi_header", "wav_demux", "wav_format", "wav_header",
    "wav_stream_chunk", "wav_stream_extent", "wav_stream_frames", "wav_stream_start",
    "y4m_frame", "y4m_header", "y4m_size", "y4m_write_frame", "y4m_write_header",
)


def build(source_root, media_build, vive_build, source, output, hooks, sanitize):
    port = source_root / "ports/ffmpeg"
    sys.path.insert(0, str(port / "upstream"))
    from avclient import client_link

    link = client_link(media_build)
    flags = ["-std=c11", "-O3", "-fPIC", "-DVIVE_WITH_VIDEO", "-DVIVE_WITH_TRANSCODE",
             "-I", source_root / "core/runtime", "-I", media_build, "-I", (media_build / "src").resolve()]
    if hooks:
        flags.append("-DVIVE_TRANSCODE_TESTS")
    if sanitize:
        flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
    hosts = [port / file for file in ("main.c", "flac_output.c", "wav_stream.c", "png_file.c",
                                      "image.c", "video_stream.c", "transcode/command.c", "transcode/host.c")]
    if (port / "media_io.c").is_file():
        hosts.append(port / "media_io.c")
    objects = [vive_build / f"{stem}.o" for stem in CONTROL_OBJECTS]
    if not (vive_build / "transcode.o").is_file():
        raise ValueError("supply a fresh matching FFmpeg-linked Vive build")
    output.parent.mkdir(parents=True, exist_ok=True)
    i = link.index("ffprobe_g")
    link[i:i+1] = [output, *flags, *hosts, source, *objects, vive_build / "libvive_g711.a", "-lz"]
    subprocess.run(link, cwd=media_build, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-root", type=Path, default=HERE.parents[3])
    parser.add_argument("--ffmpeg-build", type=Path, required=True)
    parser.add_argument("--vive-build", type=Path, required=True)
    parser.add_argument("--source", type=Path, default=HERE / "first.c")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--test-hooks", action="store_true")
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    build(args.source_root.resolve(), args.ffmpeg_build.resolve(), args.vive_build.resolve(),
          args.source.resolve(), args.output.resolve(), args.test_hooks, args.sanitize)
