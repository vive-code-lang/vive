"""Build the registered movie and amovie file sources."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {
    "selector.vive": ("movie_default_spec",),
    "pump.vive": ("movie_activate",),
    "commands.vive": ("movie_command",),
    "input.vive": ("movie_output_count", "movie_init", "movie_uninit"),
    "buffers.vive": ("movie_get_buffer", "movie_query_formats", "movie_output_props"),
}
FILTERS = "--enable-filter=movie,amovie"
COMPONENTS = (FILTERS, "--enable-filter=buffer,buffersink,abuffer,abuffersink,aformat,format",
              "--enable-demuxer=matroska,wav,avi,nut,rawvideo",
              "--enable-decoder=pcm_s16le,rawvideo,ffv1,mpeg4",
              "--enable-encoder=pcm_s16le,rawvideo,mpeg4",
              "--enable-muxer=framecrc,pcm_s16le,rawvideo,matroska")


def build_library(out, core, native, cc, flags, local):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        shutil.copyfile(header, out / header.name)
    modules = []
    for name, roots in ROOTS.items():
        source = HERE / name
        grants = (source, HERE / "pump.vive") if name == "commands.vive" else (source,)
        modules.append((source, roots, grants))
    return archive_exports(out, native, core / "runtime", cc, "movie_source.h",
                           "libvive_movie_source.a", modules,
                           ("-O3", "-fno-signed-zeros", "-fno-math-errno", *flags))


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    options = annexb_build.options(HERE, __doc__)
    annexb_build.registered(options, HERE, COMPONENTS, build_library,
                            version3=False, programs=("ffmpeg",))
