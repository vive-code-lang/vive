"""Build the checked X Window Dump decoder and encoder at FFmpeg's registered callbacks."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports, embed_exports

HERE = Path(__file__).resolve().parent
PARSER = ('xwd_scan',)
DECODE = ('xwd_read_palette', 'xwd_decode_row')
ENCODE = ('xwd_write_header', 'xwd_write_palette', 'xwd_encode_row')

def library(out, native, cc, runtime):
    inc = out / 'include'
    inc.mkdir(parents=True, exist_ok=True)
    for name in ('xwd_vive.h','view.h','decode.h','encode.h'):
        copyfile(HERE / name, inc / (name if name == 'xwd_vive.h' else 'xwd_' + name))
    copyfile(HERE / 'parser.h', inc / 'xwd_parser_surface.h')
    for name in ('vive_filter_view.h','vive_filter_planes.h'):
        copyfile(HERE.parent / 'avfilter/planes' / name, inc / name)
    copyfile(HERE.parent / 'avutil/overlap_view.h', inc / 'overlap_view.h')
    std = HERE.parents[2] / 'core/std'
    embed_exports(inc / 'xwd_view.h', native, runtime, 'VIVE_XWD_VIEW_BODY', 'xwd_vive.h',
                  [(std / 'strided_range.vive', ('byte_rows_within',), ()),
                   (std / 'strided_copy.vive', ('byte_rows_readable',), ())])
    for role in ('decode','encode'):
        driver=HERE / (role+'.vive')
        embed_exports(inc / ('xwd_'+role+'.h'),native,runtime,'VIVE_XWD_'+role.upper()+'_BODY',
                      'xwd_vive.h',[(driver,('xwd_'+role+'_frame',),True)])
    wire, pixels = HERE / 'wire.vive', HERE / 'pixels.vive'
    return archive_exports(out,native,runtime,cc,'include/xwd_vive.h','libvive_xwd_images.a',
                           [(wire,('xwd_write_header',),()),(pixels,(*DECODE,'xwd_write_palette','xwd_encode_row'),()), (HERE / 'parser.vive', PARSER, ())])
