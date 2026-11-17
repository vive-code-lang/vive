"""Build the checked AV1 and EVC framing callbacks for libavcodec."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))

from avutil.local_exports import archive_exports

AV1_MERGE = ("temporal_av1_merge",)
AV1_SPLIT = ("temporal_av1_split",)
EVC = ("temporal_evc_merge", "temporal_evc_nal", "temporal_copy")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        copyfile(header, out / header.name)
    groups = []
    for name, exports in (("av1_merge", AV1_MERGE), ("av1_split", AV1_SPLIT),
                          ("evc_merge", EVC[:1]), ("evc_wire", EVC[1:])):
        source = HERE / (name + ".vive")
        groups.append((source, exports, () if name == "evc_wire" else (source,)))
    return archive_exports(out, native, runtime, cc, "vive_temporal_framing.h",
                           "libvive_temporal_framing.a", groups)


def main():
    import argparse
    import subprocess
    from upstream.build import prepare

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--core", type=Path, default=PORT.parents[1] / "core")
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    out = args.out.resolve()
    core = args.core.resolve()
    out.mkdir(parents=True, exist_ok=True)
    link = out / "link"
    library(link, core / ".lake/build/bin/nativeC", args.cc, core / "runtime")
    filters = "av1_frame_merge,av1_frame_split,evc_frame_merge"
    flags = ["--disable-everything", "--disable-autodetect", "--disable-doc", "--disable-programs",
             "--disable-debug", "--disable-network", "--disable-avformat", "--disable-avfilter",
             "--disable-avdevice", "--disable-swscale", "--disable-swresample",
             "--cc=" + args.cc, "--enable-bsf=" + filters]
    for mode in ("stock", "checked"):
        source = out / ("src-" + mode)
        prepare(source, args.archive)
        options = flags.copy()
        if mode == "checked":
            patch = HERE / "ffmpeg.patch"
            already = subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=source,
                                     stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            if already.returncode:
                subprocess.run(["git", "apply", patch], cwd=source, check=True)
            options += ["--enable-libvive-temporal-framing", "--extra-cflags=-I" + str(link),
                        "--extra-ldflags=-L" + str(link)]
        build = out / mode
        build.mkdir(exist_ok=True)
        subprocess.run([source / "configure", *options], cwd=build, check=True)
        subprocess.run(["make", "libavcodec/libavcodec.a", "libavutil/libavutil.a"],
                       cwd=build, check=True)


if __name__ == "__main__":
    main()
