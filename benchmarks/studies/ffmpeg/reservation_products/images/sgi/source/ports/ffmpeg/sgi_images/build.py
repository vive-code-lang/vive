"""Build SGI's checked image programs and embed typed AVFrame/AVPacket ownership."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports, embed_exports

HERE = Path(__file__).resolve().parent
DECODE = ('sgi_decode_row',)
ENCODE = ('sgi_dimensions', 'sgi_start_image', 'sgi_encode_row')

def library(out, native, cc, runtime):
    inc = out / 'include'
    inc.mkdir(parents=True, exist_ok=True)
    for name in ('sgi_vive.h','view.h','decode.h','encode.h'):
        copyfile(HERE / name, inc / (name if name == 'sgi_vive.h' else 'sgi_' + name))
    for name in ('vive_filter_view.h','vive_filter_planes.h'):
        copyfile(HERE.parent / 'avfilter/planes' / name, inc / name)
    copyfile(HERE.parent / 'avutil/overlap_view.h', inc / 'overlap_view.h')
    std = HERE.parents[2] / 'core/std'
    embed_exports(inc / 'sgi_view.h', native, runtime, 'VIVE_SGI_VIEW_BODY', 'sgi_vive.h',
                  [(std / 'strided_range.vive', ('byte_rows_within',), ()),
                   (std / 'strided_copy.vive', ('byte_rows_readable',), ()),
                   (std / 'strided_disjoint.vive', ('byte_rows_relation',), ())])
    for role in ('decode','encode'):
        source = HERE / (role + '.vive')
        embed_exports(inc / ('sgi_' + role + '.h'), native, runtime, 'VIVE_SGI_' + role.upper() + '_BODY',
                      'sgi_vive.h', [(source, ('sgi_' + role + '_frame',), True)], inline_private=(source,))
    fields, pack, unpack = (HERE / s for s in ('fields.vive','pack.vive','unpack.vive'))
    return archive_exports(out,native,runtime,cc,'include/sgi_vive.h','libvive_sgi_images.a',
                           [(fields, ('sgi_dimensions','sgi_start_image'), ()), (pack, ('sgi_encode_row',), ()),
                            (unpack, ('sgi_decode_row',), ())], inline_private=(fields,pack,unpack))
