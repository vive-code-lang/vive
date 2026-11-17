"""Embed checked SGI frame and packet owners and build their row library."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports, embed_exports


HERE = Path(__file__).resolve().parent
DECODE = ('sgi_decode_row',)
ENCODE = ('sgi_dimensions', 'sgi_start_image', 'sgi_encode_row')


def library(out, native, cc, runtime):
    inc = out / 'include'
    inc.mkdir(parents=True, exist_ok=True)
    header = 'sgi_vive.h'
    copyfile(HERE / header, inc / header)
    for role in ('view', 'decode', 'encode'):
        copyfile(HERE / (role + '.h'), inc / ('sgi_' + role + '.h'))
    for name in ('vive_filter_view.h', 'vive_filter_planes.h'):
        copyfile(HERE.parent / 'avfilter/planes' / name, inc / name)
    copyfile(HERE.parent / 'avutil/overlap_view.h', inc / 'overlap_view.h')

    std = runtime.parent / 'std'
    embed_exports(inc / 'sgi_view.h', native, runtime, 'VIVE_SGI_VIEW_BODY', header,
                  [(std / 'strided_range.vive', ('byte_rows_within',), ()),
                   (std / 'strided_copy.vive', ('byte_rows_readable',), ()),
                   (std / 'strided_disjoint.vive', ('byte_rows_relation',), ())])
    for role in ('decode', 'encode'):
        source = HERE / (role + '.vive')
        embed_exports(inc / ('sgi_' + role + '.h'), native, runtime, 'VIVE_SGI_' + role.upper() + '_BODY',
                      header, [(source, ('sgi_' + role + '_frame',), True)])
    groups = [(HERE / 'fields.vive', ('sgi_dimensions', 'sgi_start_image'), ()),
              (HERE / 'pack.vive', ('sgi_encode_row',), ()),
              (HERE / 'unpack.vive', DECODE, ())]
    return archive_exports(out, native, runtime, cc, 'include/' + header, 'libvive_sgi_images.a', groups)
