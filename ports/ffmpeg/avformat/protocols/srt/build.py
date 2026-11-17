"""Build the FFmpeg Secure Reliable Transport URL callbacks."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('url_srt_open', 'url_srt_close', 'url_srt_io', 'srt_error')


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for h in HERE.glob('*.h'):
        copyfile(h, out / h.name)
    src = HERE / 'transport.vive'
    return archive_exports(out, native, runtime, cc, 'vive_srt.h', 'libvive_url_srt.a', [(src, ROOTS, (src,))])
