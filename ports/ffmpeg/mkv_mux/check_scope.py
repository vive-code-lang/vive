"""Link the native writer-capability probe to the same objects as the real CLI."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "upstream"))
from avclient import client_link

ENTRIES = ("mkv_header", "mkv_tags", "mkv_duration_tag", "mkv_clock", "mkv_duration_hint", "mkv_cluster", "mkv_block_prefix",
           "mkv_segment_patch", "mkv_duration_patch", "mkv_cue_point", "mkv_cues_prefix",
           "mkv_seekhead", "mkv_drain", "mkv_finish")


def main():
    args = argparse.ArgumentParser(description=__doc__)
    for name in ("ffmpeg-build", "app-build", "out"):
        args.add_argument("--" + name, type=Path, required=True)
    args.add_argument("--cc", default="cc")
    args.add_argument("--sanitize", action="store_true")
    opts = args.parse_args()
    ffmpeg, app, out = (p.resolve() for p in (opts.ffmpeg_build, opts.app_build, opts.out))
    flags = ["-std=c11", "-O2", "-pthread", "-I", str(ffmpeg), "-I", str((ffmpeg / "src").resolve())]
    if opts.sanitize:
        flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"]
    link = client_link(ffmpeg)
    link[0] = opts.cc
    i = link.index("ffprobe_g")
    link[i:i+1] = [out, *flags, HERE / "tests/scope.c", *(app / (name + ".o") for name in ENTRIES)]
    subprocess.run(link, cwd=ffmpeg, check=True)
    subprocess.run([out], check=True)
    print("foreign, stale, cross-thread, repeated, terminal and exhausted writer tickets pass")


if __name__ == "__main__":
    main()
