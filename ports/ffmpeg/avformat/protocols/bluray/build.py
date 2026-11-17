"""Build the Blu-ray disc URL procedures."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('url_bd_path','url_bd_open','url_bd_read','url_bd_seek')


def library(out,native,cc,runtime):
    out.mkdir(parents=True,exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header,out/header.name)
    source=HERE/'disc.vive'
    return archive_exports(out,native,runtime,cc,'vive_url_bluray.h','libvive_url_bluray.a',[(source,ROOTS,(source,))])
