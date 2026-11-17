"""Build the SBR and Parametric Stereo workers for FFmpeg's AAC decoders."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
HEADER = ('aac_sbr_header',)
PS = ('aac_ps_read',)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = 'vive_aac_sbr.h'
    for name in (header, 'aac_sbr_header_adapter.h', 'aac_ps_reader_adapter.h'):
        copyfile(HERE / name, out / name)
    ps = HERE / 'ps.vive'
    return archive_exports(out, native, runtime, cc, header, 'libvive_aac_sbr.a',
                           [(HERE / 'header.vive', HEADER, ()), (ps, PS, (ps,))])
