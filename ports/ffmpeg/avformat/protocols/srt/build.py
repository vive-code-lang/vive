"""Build the FFmpeg Secure Reliable Transport URL callbacks."""
from pathlib import Path

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('url_srt_open', 'url_srt_close', 'url_srt_io', 'srt_error')


def library(out, native, cc, runtime):
    src = HERE / 'transport.vive'
    return archive_exports(out, native, runtime, cc, 'vive_srt.h', 'libvive_url_srt.a', [(src, ROOTS, (src,))],
                           headers=HERE.glob('*.h'))
