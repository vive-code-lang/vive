"""Build FFmpeg's SFTP session, filesystem and attribute procedures."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE=Path(__file__).resolve().parent
SESSION=('url_sftp_open','url_sftp_close','url_sftp_same')
FILES=('url_sftp_seek','url_sftp_io','url_sftp_attr','url_sftp_next')
ROOTS=SESSION+FILES


def library(out,native,cc,runtime):
    out.mkdir(parents=True,exist_ok=True)
    for h in HERE.glob('*.h'):copyfile(h,out/h.name)
    session,files=HERE/'session.vive',HERE/'files.vive'
    return archive_exports(out,native,runtime,cc,'vive_url_sftp.h','libvive_url_sftp.a',
                           [(session,SESSION+('url_sftp_credentials',),(session,)),(files,FILES,(files,))])
