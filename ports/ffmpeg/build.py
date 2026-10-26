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

    def export(module, entries):
        objects = []
        for name in entries:
            source, obj = out / (name + ".c"), out / (name + ".o")
            with source.open("w") as stream:
                subprocess.run([args.native_c.resolve(), "export", PORT / (module + ".vive"),
                                name, "vive_" + name], cwd=CORE, stdout=stream, check=True)
            subprocess.run([args.cc, *flags, "-c", source, "-o", obj], check=True)
            objects.append(obj)
        return objects

    codecs = export("g711", G711)
    library = out / "libvive_g711.a"
    subprocess.run(["ar", "rcs", library, *codecs], check=True)
    formats = export("wav", ["wav_demux"]) + export("wav_mux", ["wav_header"])
    host = [PORT / "main.c"]
    if not args.audio_only:
        formats += export("qoi", ["qoi_header", "qoi_decode", "qoi_encode"])
        host += [PORT / "image.c", "-DVIVE_WITH_QOI"]
    subprocess.run([args.cc, *flags, *host, *formats, library, "-o", out / "vive-ffmpeg"], check=True)
    print(out / "vive-ffmpeg")


if __name__ == "__main__":
    main()
