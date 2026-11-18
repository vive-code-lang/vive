"""Measure the operand order in FFmpeg's compiled Layer III stereo loops."""
import errno
import os
from pathlib import Path
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def definition(text, start, end):
    first = text.index(start)
    return text[first:text.index(end, first) + len(end)]


def install_stereo_order(directory, cc, ffmpeg_source):
    profile = 0
    if ffmpeg_source is not None:
        codec = ffmpeg_source / "libavcodec"
        template = (codec / "mpegaudiodec_template.c").read_text()
        numerical = (codec / "mpegaudiodec_float.c").read_text()
        bands = (codec / "mpegaudiodec_common.c").read_text()
        dsp = (ffmpeg_source / "libavutil/float_dsp.c").read_text()
        flags = shlex.split(os.environ.get("CFLAGS", ""))
        runner = shlex.split(os.environ.get("TARGET_EXEC", ""))
        with tempfile.TemporaryDirectory() as temp:
            work = Path(temp)
            (work / "stereo_kernel.inc").write_text("\n".join((
                definition(template, "typedef struct GranuleDef {", "} GranuleDef;"),
                definition(numerical, "static const float is_table[2][16]", "\n};"),
                definition(template, "#define ISQRT2", "\n}"),
                definition(dsp, "static void butterflies_float_c(", "\n}"),
            )))
            (work / "stereo_bands.inc").write_text("\n".join(
                definition(bands, "const uint8_t ff_band_size_" + name, "\n};") for name in ("long", "short")))
            unit = HERE / "stereo_order.c"
            obj, exe = work / "upstream.o", work / "measure"
            subprocess.run([cc, "-std=c11", "-O3", "-fno-math-errno", "-fno-signed-zeros", *flags,
                            "-I", work, "-DMPA_STEREO_KERNEL", "-c", unit, "-o", obj], check=True)
            subprocess.run([cc, "-std=c11", *flags, "-I", work, unit, obj, "-o", exe], check=True)
            try:
                profile = int(subprocess.check_output([*runner, exe], text=True))
            except OSError as error:
                if error.errno not in (errno.ENOEXEC, getattr(errno, "EBADARCH", None)) and not (
                        error.errno == errno.ENOENT and not runner and exe.is_file()):
                    raise
    (directory / "vive_mp3_stereo_order.h").write_text(
        f"#define MPA_STEREO_SCALAR_ORDER UINT64_C({profile})\n" + (HERE / "stereo_dispatch.h").read_text())
    return profile
