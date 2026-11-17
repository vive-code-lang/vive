"""Compile both uses of the Matroska stereo layout and its FFmpeg metadata names."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports
from upstream.registration import checked_tables, c_string

HERE = Path(__file__).resolve().parent
READ = ("mkv_read_stereo", "mkv_bind_stereo")
WRITE = ("mkv_write_stereo",)


def library(out, native, cc, runtime):
    include = out / "mkv_stereo"
    include.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vive_mkv_stereo.h", out / "vive_mkv_stereo.h")
    for name in ("demux.h", "mux.h"):
        copyfile(HERE / name, include / name)
    source = HERE / "stereo.vive"
    pool = next(values for name, _, values in checked_tables(native, source) if name == "mkv_stereo_names")
    entries = bytes(pool).split(b"\0")[:-1]
    (include / "names.h").write_text("const char *const ff_matroska_video_stereo_mode"
                                     "[MATROSKA_VIDEO_STEREOMODE_TYPE_NB] = {\n" +
                                     "".join("    " + c_string(name) + ",\n" for name in entries) + "};\n")
    return archive_exports(out, native, runtime, cc, "vive_mkv_stereo.h", "libvive_mkv_stereo.a",
                           [(source, (*READ, *WRITE), (source,))])
