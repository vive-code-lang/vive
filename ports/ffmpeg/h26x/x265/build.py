"""Build FFmpeg's optional x265 video encoder integration."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from upstream.registration import checked_tables

HERE = Path(__file__).resolve().parent
GROUPS = {
    "config.vive": ("x265_config_init", "x265_header_bytes"),
    "frame.vive": ("x265_frame", "x265_copy_nal"),
    "records.vive": ("x265_close",),
    "picture.vive": ("x265_roi_rectangle",),
    "formats.vive": ("x265_formats",),
}
ROOTS = tuple(root for roots in GROUPS.values() for root in roots)
FLAGS = ("--enable-encoder=libx265", "--enable-parser=hevc", "--enable-decoder=rawvideo,hevc",
         "--enable-demuxer=rawvideo,yuv4mpegpipe,hevc,mov", "--enable-muxer=hevc,mp4,framecrc,framemd5,rawvideo",
         "--enable-bsf=extract_extradata,hevc_mp4toannexb")


def source_groups(runtime):
    f32 = runtime.parent / "std/ambient_f32.vive"
    f64 = runtime.parent / "std/ambient_f64.vive"
    records, picture = HERE / "records.vive", HERE / "picture.vive"
    grants = {"config.vive": (f32,), "frame.vive": (records, picture, f32, f64),
              "picture.vive": (records, f32)}
    return [(HERE / source, roots, (HERE / source, *grants.get(source, ())))
            for source, roots in GROUPS.items()]


def pixel_format_tables(native):
    (_, _, image), = checked_tables(native, HERE / "pixel_formats.vive")
    rows = []
    i = 0
    while i < len(image):
        minimum, alpha = image[i:i + 2]
        end = image.index(0, i + 2)
        name = bytes(image[i + 2:end]).decode("ascii")
        rows.append((minimum, alpha, "    AV_PIX_FMT_" + name + ","))
        i = end + 1
    lines = []
    for depth, suffix in ((8, "eight"), (10, "ten"), (12, "twelve")):
        lines.append(f"static const enum AVPixelFormat x265_csp_{suffix}[] = {{")
        lines.extend(value for minimum, alpha, value in rows if minimum <= depth and not alpha)
        lines.append("#if X265_BUILD >= 210 && FF_X265_MAX_LAYERS > 1")
        lines.extend(value for minimum, alpha, value in rows if minimum <= depth and alpha)
        lines.extend(("#endif", "    AV_PIX_FMT_NONE", "};", ""))
    return "\n".join(lines)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("vive_x265.h", "vive_x265_config.h", "x265_config_adapter.h", "x265_records_adapter.h",
                   "x265_frame_adapter.h", "x265_picture_adapter.h", "x265_formats_adapter.h"):
        copyfile(HERE / header, out / header)
    (out / "x265_pixel_formats.h").write_text(pixel_format_tables(native))
    return archive_exports(out, native, runtime, cc, "vive_x265.h", "libvive_x265.a", source_groups(runtime))
