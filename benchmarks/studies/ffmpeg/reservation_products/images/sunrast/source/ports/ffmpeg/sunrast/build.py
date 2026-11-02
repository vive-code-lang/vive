"""Embed the checked Sun Raster packet owners in their FFmpeg codec units."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports, embed_exports

HERE = Path(__file__).resolve().parent
DECODE = ('sun_decode_row', 'sun_read_palette')
ENCODE = ('sun_layout', 'sun_write_header', 'sun_encode_row', 'sun_token', 'sun_finish')

def library(out, native, cc, runtime):
    inc = out / 'include'
    inc.mkdir(parents=True, exist_ok=True)
    header = 'sunrast_vive.h'
    copyfile(HERE / header, inc / header)
    for name in ('view', 'decode', 'encode'):
        copyfile(HERE / (name + '.h'), inc / ('sun_' + name + '.h'))
    for name in ('vive_filter_view.h', 'vive_filter_planes.h'):
        copyfile(HERE.parent / 'avfilter/planes' / name, inc / name)
    copyfile(HERE.parent / 'avutil/overlap_view.h', inc / 'overlap_view.h')
    std = HERE.parents[2] / 'core/std'
    embed_exports(inc / 'sun_view.h', native, runtime, 'VIVE_SUN_VIEW_BODY', header,
                  [(std / 'strided_range.vive', ('byte_rows_within',), ()),
                   (std / 'strided_copy.vive', ('byte_rows_readable', 'byte_blit_rows'), ())])
    for role in ('decode', 'encode'):
        src = HERE / (role + '.vive')
        embed_exports(inc / ('sun_' + role + '.h'), native, runtime, 'VIVE_SUN_' + role.upper() + '_BODY',
                      header, [(src, ('sun_' + role + '_frame',), True)], inline_private=(src,))
    groups = [(HERE / 'header.vive', ('sun_layout', 'sun_write_header', 'sun_read_palette', 'sun_finish'), ()),
              (HERE / 'pixels.vive', ('sun_decode_row', 'sun_encode_row', 'sun_token'), ())]
    return archive_exports(out, native, runtime, cc, 'include/' + header, 'libvive_sunrast.a', groups,
                           inline_private=tuple(src for src, _, _ in groups))
