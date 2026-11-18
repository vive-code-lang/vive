from pathlib import Path
from ..build import wrapper_objects

HERE = Path(__file__).resolve().parent
ROOTS = ('mpa_lame_open', 'mpa_lame_encode', 'mpa_lame_scale', 'mpa_lame_close')
CALLERS = ROOTS
CODEC = 'libmp3lame'
MUXER = 'mp3'


def objects(out, native, cc, runtime, *, emitted=None):
    ambient = HERE.parents[4]/'core/std/ambient_f32.vive'
    return wrapper_objects(out, HERE/'lame.vive', ROOTS, native, cc, runtime, grants=(ambient,), observe_headers=True, emitted=emitted)
