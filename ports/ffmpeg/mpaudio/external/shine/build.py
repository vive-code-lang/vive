from pathlib import Path
from ..build import wrapper_objects

HERE = Path(__file__).resolve().parent
ROOTS = ('mpa_shine_open', 'mpa_shine_encode', 'mpa_shine_close')


def objects(out, native, cc, runtime, *, emitted=None):
    return wrapper_objects(out, HERE/'shine.vive', ROOTS, native, cc, runtime, observe_headers=True, emitted=emitted)

CODEC = 'libshine'
MUXER = 'mp3'
CALLERS = ROOTS
