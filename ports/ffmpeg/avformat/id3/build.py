"""Build FFmpeg's shared ID3 readers and writers."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
HEADER = ('id3_header_match', 'id3_header_length')
V1 = ('id3v1_read',)


def library(out, native, cc, runtime):
    out.mkdir(exist_ok=True, parents=True)
    for source, target in [('vive_id3.h', 'vive_id3.h'), ('header_api.h', 'vive_id3_header_api.h'),
                           ('v1_api.h', 'vive_id3v1_api.h')]:
        shutil.copyfile(HERE / source, out / target)
    v1 = HERE / 'v1.vive'
    return archive_exports(out, native, runtime, cc, 'vive_id3.h', 'libvive_id3.a',
                           [(HERE / 'header.vive', HEADER, ()), (v1, V1, (v1,))])
