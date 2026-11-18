"""Build the Android ContentResolver URL procedures."""
from pathlib import Path
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('url_android_mode','url_android_open')


def library(out,native,cc,runtime):
    source=HERE/'content.vive'
    return archive_exports(out,native,runtime,cc,'vive_url_android.h','libvive_url_android.a',[(source,ROOTS,(source,))],
                           headers=HERE.glob('*.h'))
