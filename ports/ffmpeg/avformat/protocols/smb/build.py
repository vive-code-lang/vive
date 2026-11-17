"""Build FFmpeg's SMB session, filesystem and attribute procedures."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE=Path(__file__).resolve().parent
SESSION=('url_smb_open','url_smb_close','url_smb_seek','url_smb_io')
FILES=('url_smb_entry','url_smb_attributes','url_smb_next')
ROOTS=SESSION+FILES


def library(out,native,cc,runtime):
    out.mkdir(parents=True,exist_ok=True)
    for h in HERE.glob('*.h'):copyfile(h,out/h.name)
    session,files=HERE/'session.vive',HERE/'directory.vive'
    return archive_exports(out,native,runtime,cc,'vive_url_smb.h','libvive_url_smb.a',
                           [(session,SESSION,(session,)),(files,FILES,(files,))])
