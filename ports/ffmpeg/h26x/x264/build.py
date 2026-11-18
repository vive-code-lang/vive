"""Build FFmpeg's libx264 and libx264rgb adapters against the installed x264 library."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

WIRE = ("x264_copy", "x264_packet", "x264_extradata", "x264_avcc")
OUTPUT = ("x264_lookup", "x264_encoded", "x264_close", "x264_flush")
OPTIONS = {
    "values": ("x264_pixel_format",),
    "hdr": ("x264_mastering_display", "x264_initial_side_data"),
    "text": ("x264_parse_option", "x264_option_string"),
    "init": ("x264_configure",),
}
INPUT = ("x264_input", "x264_roi_rectangle", "x264_mb_map")
ROOTS = (*INPUT, *WIRE, *OUTPUT, "x264_sse", *(name for group in OPTIONS.values() for name in group))
FLAGS = ("--enable-gpl", "--enable-libx264", "--enable-encoder=libx264,libx264rgb",
         "--enable-decoder=h264,rawvideo", "--enable-parser=h264",
         "--enable-demuxer=h264,rawvideo,mov,matroska",
         "--enable-muxer=h264,rawvideo,mp4,mov,matroska,framecrc,framemd5,null")


def library(out, native, cc, runtime, flags=()):
    include = out / "x264"
    include.mkdir(parents=True, exist_ok=True)
    for name in ("formats.h", "wire.h", "picture.h", "reconfigure.h", "output.h"):
        copyfile(HERE / name, include / name)
    wire, output, quality = (HERE / name for name in ("wire.vive", "output.vive", "quality.vive"))
    f64 = HERE.parents[3] / "core/std/ambient_f64.vive"
    options = HERE / "options"
    (include / "options").mkdir(exist_ok=True)
    for name in ("parse.h", "hdr.h", "init.h", "fields.inc"):
        copyfile(options / name, include / "options" / name)
    groups = [(wire, WIRE, (wire,)), (output, OUTPUT, (output,)),
              (quality, ("x264_sse",), (quality, f64))]
    picture = HERE / "picture.vive"
    groups.append((picture, INPUT, (picture, HERE / "reconfigure.vive", f64.with_name("ambient_f32.vive"))))
    for name, roots in OPTIONS.items():
        source = options / (name + ".vive")
        grants = (source, options / "values.vive") if name == "init" else (source,)
        groups.append((source, roots, grants))
    return archive_exports(out, native, runtime, cc, "vive_x264.h", "libvive_x264.a",
                           groups, flags, generated_header=True)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
