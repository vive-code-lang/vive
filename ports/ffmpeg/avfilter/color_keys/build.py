"""Build the registered RGB and YUV key and hold filters."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {
    "color": ("key_rgb_row",),
    "chroma": ("key_chroma_color", "key_chroma_pixel", "key_chroma_row", "key_hold_row", "key_hold_shared_row"),
    "frame": ("key_frame", "key_slice", "key_plane_extent"),
}
FILTER = "--enable-filter=colorkey,colorhold,chromakey,chromahold"
FLAGS = (FILTER, "--enable-filter=format,scale,overlay,sendcmd,split,nullsink,vflip",
         "--enable-demuxer=rawvideo,mpegps,image_ppm_pipe", "--enable-decoder=rawvideo,cavs,ppm",
         "--enable-parser=cavsvideo", "--enable-encoder=rawvideo,pcm_s16le", "--enable-muxer=rawvideo,framecrc")


def build_library(out, core, native, cc, flags, local):
    out.mkdir(parents=True, exist_ok=True)
    for header in (*HERE.glob("*.h"), *(HERE.parent / "planes").glob("*.h")):
        copyfile(header, out / header.name)
    color = HERE / "color.vive"
    groups = [(HERE / (name + ".vive"), roots, (HERE / (name + ".vive"), color) if name == "chroma"
               else (HERE / (name + ".vive"),)) for name, roots in ROOTS.items()]
    rows = core / "std/strided_range.vive"
    groups.append((rows, ("key_rows_within",), ()))
    return archive_exports(out, native, core / "runtime", cc, "vive_video_keys.h", "libvive_video_keys.a",
                           groups, ("-O3", "-fno-math-errno", *flags),
                           procedures={"key_rows_within": "byte_rows_within"})


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, build_library, programs=("ffmpeg",), version3=False)
