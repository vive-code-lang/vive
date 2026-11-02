"""Build the Targa pixel operations and embed the checked packet and frame owners."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports, embed_exports

HERE = Path(__file__).resolve().parent
ENCODE = ('tga_dimensions', 'tga_pack_row', 'tga_copy_row', 'tga_start_image', 'tga_finish_image')
DECODE = ('tga_unpack_row', 'tga_read_palette')
CINEWAVE = ('tga_y216_plane',)

def library(out, native, cc, runtime):
    inc = out / 'include'
    inc.mkdir(parents=True, exist_ok=True)
    header = 'targa_vive.h'
    copyfile(HERE / header, inc / header)
    for name in ('view', 'output', 'decode', 'encode', 'cinewave'):
        copyfile(HERE / (name + '.h'), inc / ('tga_' + name + '.h'))
    for name in ('vive_filter_view.h','vive_filter_planes.h'):
        copyfile(HERE.parent / 'avfilter/planes' / name, inc / name)
    copyfile(HERE.parent / 'avutil/overlap_view.h', inc / 'overlap_view.h')
    std = HERE.parents[2] / 'core/std'
    embed_exports(inc / 'tga_view.h', native, runtime, 'VIVE_TGA_VIEW_BODY', header,
                  [(std / 'strided_range.vive', ('byte_rows_within',), ()),
                   (std / 'strided_copy.vive', ('byte_rows_readable', 'byte_blit_rows'), ()),
                   (std / 'strided_disjoint.vive', ('byte_rows_relation',), ())])
    for role, name in [('decode', 'tga_decode_frame'), ('encode', 'tga_encode_frame'), ('cinewave', 'tga_y216_frame')]:
        source = HERE / (role + '.vive')
        embed_exports(inc / ('tga_' + role + '.h'), native, runtime, 'VIVE_TGA_' + role.upper() + '_BODY',
                      header, [(source, (name,), True)], inline_private=(source,))
    groups = [(HERE / 'header.vive', ('tga_dimensions', 'tga_read_palette', 'tga_start_image', 'tga_finish_image'), ()),
              (HERE / 'pixels.vive', ('tga_unpack_row', 'tga_pack_row', 'tga_copy_row'), ()),
              (HERE / 'y216.vive', CINEWAVE, ())]
    return archive_exports(out, native, runtime, cc, 'include/' + header, 'libvive_targa.a', groups,
                           inline_private=tuple(src for src, _, _ in groups))
