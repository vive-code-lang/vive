"""Build the shared AVC/HEVC profile and level selectors with FFmpeg's bitstream filters."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from upstream.registration import checked_tables, c_string

AVC = ("h264_level",)
HEVC = ("h265_profile", "h265_level")
FLAGS = ("--enable-parser=h264,hevc", "--enable-decoder=h264,hevc", "--enable-demuxer=h264,hevc,mov",
         "--enable-bsf=h264_metadata,hevc_metadata", "--enable-muxer=h264,hevc,framecrc")


# The returned FFmpeg descriptor pointers carry names and the full public
# structures, including two binary32 factors. Source tables express both
# factors in thousandths so the native initializer is an exact decimal.
def descriptors(out, native):
    data = {name: values for name, _, values in checked_tables(native, HERE / "descriptors.vive")}
    groups = (("avc", (("h264_levels", "H264LevelDescriptor", 10),)),
              ("hevc", (("h265_levels", "H265LevelDescriptor", 12),
                        ("h265_profiles", "H265ProfileDescriptor", 17))))
    for codec, arrays in groups:
        lines = ["/* SPDX-License-Identifier: LGPL-2.1-or-later */"]
        for name, ctype, width in arrays:
            names = bytes(data[name + "_names"]).split(b"\0")[:-1]
            values = data[name + "_fields"]
            lines.append(f"static const {ctype} {name}[] = {{")
            for i, label in enumerate(names):
                fields = values[i*width:(i+1)*width]
                entries = list(map(str, fields))
                if name == "h265_profiles":
                    for j in (14, 15):
                        entries[j] = f"{fields[j] // 1000}.{fields[j] % 1000:03}f"
                lines.append("    { " + ", ".join([c_string(label), *entries]) + " },")
            lines.append("};")
        (out / (codec + "_level_descriptors.h")).write_text("\n".join(lines) + "\n")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_h26x_levels.h", "avc_levels_adapter.h", "hevc_levels_adapter.h"):
        copyfile(HERE / name, out / name)
    descriptors(out, native)
    src = HERE / "levels.vive"
    return archive_exports(out, native, runtime, cc, "vive_h26x_levels.h", "libvive_levels.a",
                           [(src, (*AVC, *HEVC), ())], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
