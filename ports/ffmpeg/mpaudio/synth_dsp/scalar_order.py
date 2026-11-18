"""Identify the discarded FP operations emitted for FFmpeg's scalar DCT."""
import errno
import os
from pathlib import Path
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def scalar_dct_order(cc, ffmpeg_source):
    if ffmpeg_source is None:
        return -1
    source = (ffmpeg_source / "libavcodec/dct32_template.c").read_text()
    # Only fixed arithmetic needs FFmpeg's config and math headers. Compile the
    # original floating function as its own object to preserve the optimizer's
    # view of the externally callable, variable-input DCT.
    body = "\n".join(line for line in source.splitlines() if not line.startswith("#include"))
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        unit, obj, probe = work / "dct.c", work / "dct.o", work / "dct-order"
        unit.write_text("#include <stdint.h>\n#include <math.h>\n#define DCT32_FLOAT 1\n" + body + "\n")
        flags = shlex.split(os.environ.get("CFLAGS", ""))
        subprocess.run([cc, "-O3", "-fno-math-errno", "-fno-signed-zeros", *flags,
                        "-UCONFIG_LIBVIVE_MPAUDIO", "-DCONFIG_LIBVIVE_MPAUDIO=0", "-c", unit, "-o", obj], check=True)
        subprocess.run([cc, *flags, HERE / "scalar_order.c", obj, "-lm", "-o", probe], check=True)
        runner = shlex.split(os.environ.get("TARGET_EXEC", ""))
        try:
            return int(subprocess.check_output([*runner, probe], text=True))
        except OSError as error:
            if error.errno in (errno.ENOEXEC, getattr(errno, "EBADARCH", None)):
                return -1
            if not runner and error.errno == errno.ENOENT:
                return -1
            raise
