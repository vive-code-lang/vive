"""Build the registered SubRip muxer with the FFmpeg C compiler."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
NAMES = ('srt_header', 'srt_packet')


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ('srt_calls.h', 'srt_vive.h'):
        shutil.copyfile(HERE / header, out / header)
    module = HERE / 'mux.vive'
    return archive_exports(out, native, runtime, cc, 'srt_calls.h', 'libvive_srt.a',
                           ((module, NAMES, (module,)),))
