"""Register the checked MJPEG frame header and pixel-format policy."""
from pathlib import Path
import shutil
from avutil.local_exports import archive_exports
from upstream.registration import checked_tables

HERE = Path(__file__).resolve().parent
ROOTS = ("mjpeg_sof_header", "mjpeg_sof_clear_palette")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for name in ("sof_vive.h", "sof_adapter.h"):
        shutil.copyfile(HERE / name, link / name)
    # Surface owns the format keys. The target's libavutil definitions
    # resolve native-endian aliases and public enum values at compile time.
    with (link / "sof_formats.h").open("w") as out:
        out.write("static const enum AVPixelFormat vive_sof_formats[] = {\n")
        for name, _, values in checked_tables(compiler, HERE / "formats.vive"):
            tag = name.removeprefix("mjpeg_fmt_").upper()
            key, = values
            out.write(f"    [{key}] = AV_PIX_FMT_{tag},\n")
        out.write("};\nenum ViveSOFError {\n")
        for name, _, values in checked_tables(compiler, HERE / "diagnostics.vive"):
            key, = values
            out.write(f"    VIVE_{name.upper()} = {key},\n")
        out.write("};\n")
    frame = HERE / "frame.vive"
    groups = ((frame, (ROOTS[0],), (frame,)), (HERE / "palette.vive", (ROOTS[1],), ()))
    return archive_exports(link, compiler, runtime, cc, "sof_vive.h", "libvive_mjpeg_sof.a", groups)
