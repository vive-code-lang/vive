"""Identify how the target compiler groups FFmpeg's scalar MPEG window."""
import errno
from functools import cache
import os
from pathlib import Path
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def window_profile(cc, ffmpeg_source):
    if ffmpeg_source is None:
        return 0
    return _profile(cc, ffmpeg_source, tuple(shlex.split(os.environ.get('CFLAGS', ''))),
                    tuple(shlex.split(os.environ.get('TARGET_EXEC', ''))))


@cache
def _profile(cc, ffmpeg_source, flags, runner):
    source = (ffmpeg_source / 'libavcodec/mpegaudiodsp_template.c').read_text()
    floating = source[source.index('#define RENAME(n) n##_float'):]
    operations = floating[:floating.index('#else')]
    window = source[source.index('#define SUM8('):source.index('/* 32 sub band synthesis filter.')]
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        unit, obj, probe = (directory / name for name in ('window.c', 'window.o', 'profile'))
        unit.write_text('#include <stddef.h>\n#include <string.h>\n#define USE_FLOATS 1\n'
                        '#define MPA_INT float\n#define INTFLOAT float\n#define OUT_INT float\n'
                        + operations + window)
        subprocess.run([cc, '-O3', '-fno-math-errno', '-fno-signed-zeros', *flags,
                        '-c', unit, '-o', obj], check=True)
        subprocess.run([cc, '-std=c11', *flags, HERE / 'window_profile.c', obj, '-o', probe], check=True)
        try:
            return int(subprocess.check_output([*runner, probe], text=True))
        except OSError as error:
            foreign = error.errno in (errno.ENOEXEC, getattr(errno, 'EBADARCH', None))
            if not foreign and not (error.errno == errno.ENOENT and not runner and probe.is_file()):
                raise
            return -1
