from pathlib import Path
from ..build import wrapper_objects

HERE = Path(__file__).resolve().parent
ROOTS = ('mpa_twolame_open', 'mpa_twolame_encode', 'mpa_twolame_close')
CALLERS = ROOTS
CODEC = 'libtwolame'
MUXER = 'mp2'


def objects(out, native, cc, runtime, *, emitted=None):
    ambient = HERE.parents[4]/'core/std/ambient_f32.vive'
    return wrapper_objects(out, HERE/'twolame.vive', ROOTS, native, cc, runtime, grants=(ambient,), emitted=emitted)
