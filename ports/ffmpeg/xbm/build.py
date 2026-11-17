"""Build the registered XBM encode/decode callbacks and borrowed row workers."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports, embed_exports


HERE = Path(__file__).resolve().parent
AVUTIL = HERE.parent / 'avutil'
DECODE = ('xbm_read_row', 'xbm_writable')
WRITE = ('xbm_write_header', 'xbm_write_row', 'xbm_write_end')
ENCODE = (*WRITE, 'xbm_readable')


def library(out, native, cc, runtime):
    inc = out / 'include'
    inc.mkdir(parents=True, exist_ok=True)
    header = 'xbm_vive.h'
    copyfile(HERE / header, inc / header)
    for role in ('decode', 'encode'):
        adapter = inc / f'xbm_{role}.h'
        copyfile(HERE / f'{role}.h', adapter)
        copyfile(AVUTIL / f'{role}r_planes.h', inc / f'xbm_{role}r_planes.h')
        source = HERE / f'{role}.vive'
        embed_exports(adapter, native, runtime, f'VIVE_XBM_{role.upper()}_BODY', header,
                      [(source, (f'xbm_{role}_frame',), True)])
    groups = [(HERE / 'read.vive', DECODE[:1], ()), (HERE / 'write.vive', WRITE, ()),
              (AVUTIL / 'decoder_planes.vive', ('xbm_writable',), ()),
              (AVUTIL / 'encoder_planes.vive', ('xbm_readable',), ())]
    return archive_exports(out, native, runtime, cc, 'include/' + header, 'libvive_xbm.a', groups,
                           procedures={'xbm_writable': 'decoder_writable_plane', 'xbm_readable': 'encoder_readable_plane'})
