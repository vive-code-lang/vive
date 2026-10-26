"""Link the checked packet loop and host adapter against an existing FFmpeg 8.1.1 build."""
import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CORE = ROOT / "core"
DEFAULT_BUILD = ROOT / ".research-cache/ffmpeg/vive-media-builtin/vive"
NATIVE = CORE / ".lake/build/bin/nativeC"
sys.path.insert(0, str(HERE.parent / "upstream"))
from avclient import client_link


def build(exe, ffmpeg, native=NATIVE, test_hooks=False, sanitize=False, source_dir=HERE):
    ffmpeg, exe = ffmpeg.resolve(), exe.resolve()
    link = client_link(ffmpeg)
    flags = ["-fsanitize=address,undefined", "-fno-omit-frame-pointer"] if sanitize else []
    exe.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix="vive-ffprobe-") as tmp:
        temp = Path(tmp).resolve()
        source = temp / "probe.c"
        source.write_bytes(subprocess.check_output([native, "export", source_dir / "probe.vive", "show_packets", "vive_show_packets",
                                                   "--trust-foreign-module", source_dir / "demux.vive"]))
        objects = []
        for src in (source, source_dir / "host.c"):
            obj = temp / (src.stem + ".o")
            subprocess.run([link[0], "-std=c11", "-O2", *flags, *(["-DVIVE_PACKET_TESTS"] if test_hooks else []),
                            "-I", CORE / "runtime", "-I", ffmpeg, "-I", (ffmpeg / "src").resolve(),
                            "-c", src, "-o", obj], check=True)
            objects.append(str(obj))
        i = link.index("ffprobe_g")
        link[i:i+1] = [str(exe), *objects, *flags]
        subprocess.run(link, cwd=ffmpeg, check=True)
    return exe


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--ffmpeg-build", type=Path, default=DEFAULT_BUILD)
    p.add_argument("--native-c", type=Path, default=NATIVE)
    p.add_argument("--output", type=Path, default=HERE / "build/vive-ffprobe")
    p.add_argument("--test-hooks", action="store_true")
    p.add_argument("--sanitize", action="store_true")
    args = p.parse_args()
    print(build(args.output, args.ffmpeg_build, args.native_c, args.test_hooks, args.sanitize))
