"""Build FFmpeg's checked adapter to the optional librtmp library."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('librtmp_log_level','librtmp_open','librtmp_result','librtmp_pause','librtmp_seek')


def library(out,native,cc,runtime):
    out.mkdir(parents=True,exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header,out/header.name)
    source = HERE/'protocol.vive'
    return archive_exports(out,native,runtime,cc,'vive_external_rtmp.h','libvive_external_rtmp.a',[(source,ROOTS,(source,))])
