"""Build the checked Vive media modules and the file/pipe host."""

import argparse
import os
from pathlib import Path
import subprocess


PORT = Path(__file__).resolve().parent
CORE = PORT.parents[1] / "core"
DEFAULT_OUT = CORE.parent / ".research-cache/ffmpeg/vive"
G711 = ("decode_mulaw", "decode_alaw", "encode_mulaw", "encode_alaw")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT)
    parser.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("--audio-only", action="store_true")
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    flags = ["-std=c11", "-O3", "-fPIC", "-I", str(CORE / "runtime")]

    def export(module, entries, directory=PORT):
        objects = []
        for name in entries:
            source, obj = out / (name + ".c"), out / (name + ".o")
            with source.open("w") as stream:
                subprocess.run([args.native_c.resolve(), "export", directory / (module + ".vive"),
                                name, "vive_" + name], cwd=CORE, stdout=stream, check=True)
            subprocess.run([args.cc, *flags, "-c", source, "-o", obj], check=True)
            objects.append(obj)
        return objects

    codecs = export("g711", G711)
    library = out / "libvive_g711.a"
    subprocess.run(["ar", "rcs", library, *codecs], check=True)
    formats = export("wav", ["wav_demux", "wav_format"]) + export("wav_mux", ["wav_header"])
    formats += export("wav_stream", ["wav_stream_start", "wav_stream_chunk", "wav_stream_extent", "wav_stream_frames"])
    formats += export("adpcm_ima", ["ima_wav_pcm_bytes", "decode_ima_wav_block"])
    formats += export("flac_framing", ["flac_stream_info", "flac_total_samples"]) + export("flac", ["flac_frame"])
    formats += export("flac_encode", ["flac_encode_frame"]) + export("flac_output", ["flac_output_header"])
    formats += export("md5", ["md5_init", "md5_update", "md5_final"], CORE / "std")
    formats += export("pcm24", ["decode_s24be", "encode_s24be"])
    host = [PORT / "main.c", PORT / "flac_output.c", PORT / "wav_stream.c"]
    libraries = [library]
    if not args.audio_only:
        formats += export("qoi", ["qoi_header", "qoi_decode", "qoi_encode"])
        formats += export("png_file", ["png_file_header", "png_file_plan", "png_file_collect", "png_file_render"])
        host.append(PORT / "png_file.c")
        libraries.append("-lz")
        formats += export("y4m", ["y4m_header", "y4m_frame", "y4m_size", "y4m_write_header", "y4m_write_frame"])
        host += [PORT / "image.c", PORT / "video_stream.c", "-DVIVE_WITH_VIDEO"]
    subprocess.run([args.cc, *flags, *host, *formats, *libraries, "-o", out / "vive-ffmpeg"], check=True)
    print(out / "vive-ffmpeg")


if __name__ == "__main__":
    main()
