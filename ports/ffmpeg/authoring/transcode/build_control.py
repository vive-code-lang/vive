"""Relink the public video command with the independently authored C driver."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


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
    # The C driver replaces transcode. Its raw-only host has no remux, filter or QOI packet writer.
    # G.711's four entry points already come from libvive_g711.a.
    skip = {"transcode", "remux", "hflip_row", "qoi_encode_frame",
            "decode_alaw", "encode_alaw", "decode_mulaw", "encode_mulaw"}
    objects = sorted(obj for obj in vive_build.glob("*.o") if obj.stem not in skip)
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
