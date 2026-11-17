"""Embed the XPM frame owner and export its checked text and palette workers."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports, embed_exports


HERE = Path(__file__).resolve().parent
TEXT = ('xpm_snapshot', 'xpm_parameters')
PALETTE = ('xpm_read_palette', 'xpm_read_row')
ROOTS = (*TEXT, *PALETTE, 'xpm_writable')


def library(out, native, cc, runtime):
    inc = out / 'include'
    inc.mkdir(parents=True, exist_ok=True)
    header = 'xpm_vive.h'
    copyfile(HERE / header, inc / header)
    copyfile(HERE.parent / 'avutil/decoder_planes.h', inc / 'xpm_decoder_planes.h')
    adapter = inc / 'xpm_decode.h'
    copyfile(HERE / 'decode.h', adapter)
    embed_exports(adapter, native, runtime, 'VIVE_XPM_DECODE_BODY', header,
                  [(HERE / 'decode.vive', ('xpm_decode_frame', 'xpm_close'), True)])
    groups = [(HERE / 'text.vive', TEXT, ()), (HERE / 'palette.vive', PALETTE, ()),
              (HERE.parent / 'avutil/decoder_planes.vive', ('xpm_writable',), ())]
    return archive_exports(out, native, runtime, cc, 'include/' + header, 'libvive_xpm.a', groups,
                           procedures={'xpm_writable': 'decoder_writable_plane'})
