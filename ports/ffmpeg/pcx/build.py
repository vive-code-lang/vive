"""Build the PC Paintbrush codec from checked headers, palettes and rows."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports, embed_exports

HERE = Path(__file__).resolve().parent
DECODE = ('pcx_decode_rows', 'pcx_read_palette')
ENCODE = ('pcx_begin_image', 'pcx_finish_palette', 'pcx_pack_line')


def library(out, native, cc, runtime):
    include = out / 'include'
    include.mkdir(parents=True, exist_ok=True)
    for name in ('pcx_vive.h', 'pcx_view.h', 'decode.h', 'encode.h'):
        target = 'pcx_' + name if name in ('decode.h', 'encode.h') else name
        copyfile(HERE / name, include / target)
    for name in ('vive_filter_planes.h', 'vive_filter_view.h'):
        copyfile(HERE.parent / 'avfilter/planes' / name, include / name)
    copyfile(HERE.parent / 'avutil/overlap_view.h', include / 'overlap_view.h')
    std = HERE.parents[2] / 'core/std'
    embed_exports(include / 'pcx_view.h', native, runtime, 'VIVE_PCX_VIEW_BODY', 'pcx_vive.h',
                  [(std / 'strided_range.vive', ('byte_rows_within',), ()),
                   (std / 'strided_copy.vive', ('byte_rows_readable',), ())])
    for role in ('decode', 'encode'):
        driver = HERE / (role + '.vive')
        embed_exports(include / ('pcx_' + role + '.h'), native, runtime,
                      'VIVE_PCX_' + role.upper() + '_BODY', 'pcx_vive.h',
                      [(driver, ('pcx_' + role + '_frame_checked',), True)])
    return archive_exports(out, native, runtime, cc, 'include/pcx_vive.h', 'libvive_pcx.a',
                           [(HERE / 'header.vive', ('pcx_read_palette',), ()),
                            (HERE / 'rows.vive', ('pcx_pack_line',), ()),
                            (HERE / 'raster.vive', ('pcx_decode_rows',), ()),
                            (HERE / 'payload.vive', ('pcx_begin_image', 'pcx_finish_palette'), ())])
