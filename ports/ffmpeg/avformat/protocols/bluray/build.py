"""Build the Blu-ray disc URL procedures."""
from pathlib import Path
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('url_bd_path','url_bd_open','url_bd_read','url_bd_seek')


def library(out,native,cc,runtime):
    source=HERE/'disc.vive'
    return archive_exports(out,native,runtime,cc,'vive_url_bluray.h','libvive_url_bluray.a',[(source,ROOTS,(source,))],
                           headers=HERE.glob('*.h'))
