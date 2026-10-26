"""Build the disjoint-output diagnostic in a new isolated FFmpeg directory.

The public filter and stock archive stay the same. Writable planes use the
existing in-place entry, while shared planes read the input directly instead
of first copying its bytes into the output. This is an experimental control.
"""

import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from volume_build import CACHE, CORE, OUT, build


def disjoint_source(source, small, wide):
    guard = "  le gain 0x7fffffff else refused\n"
    sig = "proc volume_s16le_copy in src:bytes dst:mutbytes gain:word out?:word ok = out err =\n"
    if wide:
        maps = (f"private map volume_narrow_out u16le u16le {small} with word\n"
                f"private map volume_wide_out u16le u16le {wide} with word\n")
        body = ("  lt gain 0x10000 -> narrow wide\nnarrow:\n"
                "  call volume_narrow_out src dst gain out else refused\n  return ok\nwide:\n"
                "  call volume_wide_out src dst gain out else refused\n")
    else:
        maps = f"private map volume_disjoint u16le u16le {small} with word\n"
        body = "  call volume_disjoint src dst gain out else refused\n"
    return source + "\n" + maps + sig + guard + body + "  return ok\nrefused:\n  return err\nend\n"


def disjoint_adapter():
    original = (HERE / "volume_plane.h").read_text()
    before = "        memcpy(dst, src, bytes);"
    declaration = ("extern bool vive_volume_s16le_copy(const uint8_t *, size_t, uint8_t *, "
                   "size_t, uint64_t, uint64_t *);\n")
    if original.count(before) != 1:
        raise ValueError("the original plane adapter no longer has its measured copy path")
    return original.replace("/* FFmpeg S16", declaration + "\n/* FFmpeg S16").replace(before,
        "        if (!vive_volume_s16le_copy(src, bytes, dst, bytes, gain, &written) || written != bytes)\n"
        "            return AVERROR_EXTERNAL;\n        return 0;")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path, help="a new build directory")
    parser.add_argument("--stock-builds", type=Path, default=OUT)
    parser.add_argument("--volume-source", required=True, type=Path)
    parser.add_argument("--mapper", required=True, help="sole scalar, or the 0..65535-gain scalar")
    parser.add_argument("--wide-mapper", help="optional scalar for Q8 gain >= 65536")
    parser.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--archive", type=Path, default=CACHE / "n8.1.1.tar.gz")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("-j", type=int, default=8)
    a = parser.parse_args()
    out, compiler = a.out.resolve(), a.native_c.resolve()
    out.mkdir(parents=True)
    for name in ("stock", "src-stock"):
        (out / name).symlink_to(a.stock_builds.resolve() / name, target_is_directory=True)
    source = out / "volume.vive"
    source.write_text(disjoint_source(a.volume_source.read_text(), a.mapper, a.wide_mapper))
    build(out, a.archive.resolve(), "vive", compiler, a.cc, a.j, source)
    link = out / "link"
    with (link / "volume_copy.c").open("w") as stream:
        subprocess.run([compiler, "export", source, "volume_s16le_copy", "vive_volume_s16le_copy"],
                       stdout=stream, check=True)
    subprocess.run([a.cc, "-O3", "-std=c11", "-fPIC", "-I", CORE / "runtime", "-c",
                    link / "volume_copy.c", "-o", link / "volume_copy.o"], check=True)
    subprocess.run(["ar", "r", link / "libvive_volume.a", link / "volume_copy.o"], check=True)
    filters = out / "src-vive/libavfilter"
    (filters / "volume_plane.h").write_text(disjoint_adapter())
    # The initial FFmpeg is already linked and its archive may share a
    # filesystem timestamp with the new object. Relink these exact targets.
    for prerequisite, target in [("src/libavfilter/af_volume.c", "libavfilter/libavfilter.a"),
                                 ("libavfilter/libavfilter.a", "ffmpeg_g"), ("ffmpeg_g", "ffmpeg")]:
        subprocess.run(["make", f"-j{a.j}", "-W", prerequisite, target], cwd=out / "vive", check=True)
    print(out / "vive/ffmpeg")


if __name__ == "__main__":
    main()
