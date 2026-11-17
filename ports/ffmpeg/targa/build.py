"""Build the Targa codec workers and embed their checked frame owners in FFmpeg."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports, embed_exports

HERE = Path(__file__).resolve().parent
AVUTIL = HERE.parent / 'avutil'
DECODE = ('tga_palette', 'tga_pixels', 'tga_writable', 'tga_rows_relation')
ENCODE = ('tga_encode_packet', 'tga_encodable', 'tga_readable')
Y216 = ('tga_y216_row', 'tga_writable', 'tga_disjoint')


def library(out, native, cc, runtime):
    inc = out / 'include'
    inc.mkdir(parents=True, exist_ok=True)
    header = 'targa_vive.h'
    copyfile(HERE / header, inc / header)
    copyfile(HERE / 'frame.h', inc / 'tga_frame.h')
    for role in ('encoder', 'decoder'):
        copyfile(AVUTIL / f'{role}_planes.h', inc / f'tga_{role}_planes.h')
    owners = {'decode': ('frame', 'tga_decode_frame'), 'encode': ('packet', 'tga_encode_frame'),
              'y216': ('y216_frame', 'tga_y216_frame')}
    for role, (source, root) in owners.items():
        adapter = inc / f'tga_{role}.h'
        copyfile(HERE / (role + '.h'), adapter)
        embed_exports(adapter, native, runtime, f'VIVE_TGA_{role.upper()}_BODY', header,
                      [(HERE / (source + '.vive'), (root,), True)])
    groups = [(HERE / 'decode.vive', DECODE[:2], ()), (HERE / 'encode.vive', ENCODE[:2], ()),
              (HERE / 'y216.vive', Y216[:1], ()),
              (AVUTIL / 'decoder_planes.vive', ('tga_writable', 'tga_disjoint'), ()),
              (AVUTIL / 'encoder_planes.vive', ('tga_readable',), ()),
              (runtime.parent / 'std/strided_disjoint.vive', ('tga_rows_relation',), ())]
    procedures = dict(tga_writable='decoder_writable_plane', tga_readable='encoder_readable_plane',
                      tga_disjoint='decoder_planes_disjoint', tga_rows_relation='byte_rows_relation')
    return archive_exports(out, native, runtime, cc, 'include/' + header, 'libvive_targa.a',
                           groups, procedures=procedures)
