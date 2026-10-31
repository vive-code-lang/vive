"""Emit the registered GIF image coder with its bounded FFmpeg frame adapters."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
AVUTIL = HERE.parent / 'avutil'
ENCODER = {
    'palette.vive': ('gif_palette_alpha', 'gif_compact_palette'),
    'crop.vive': ('gif_image_crop', 'gif_spare_index'),
    'packet.vive': ('gif_screen_write', 'gif_image_write', 'gif_write_subblocks', 'gif_transform_row'),
}
ENCODER_ROOTS = tuple(name for roots in ENCODER.values() for name in roots) + ('gif_encoder_plane',)

DECODER = {
    'parse.vive': ('gif_image_screen', 'gif_next_image', 'gif_image_descriptor'),
    'canvas.vive': ('gif_prepare_canvas', 'gif_paint_row'),
}
BORROWED = {
    'gif_encoder_plane': (AVUTIL/'encoder_planes.vive','encoder_readable_plane'),
    'gif_decoder_plane': (AVUTIL/'decoder_planes.vive','decoder_writable_plane'),
    'gif_canvases_disjoint': (HERE/'canvas.vive','gif_canvases_disjoint'),
    'gif_copy_canvas': (HERE.parents[2]/'core/std/strided_copy.vive','byte_blit_rows'),
    'gif_codec_signature': (HERE.parent/'gif_wire/fields.vive','gif_signature'),
}
DECODER_ROOTS = tuple(name for names in DECODER.values() for name in names) + tuple(BORROWED)[1:]

def library(out,native,cc,runtime):
    out.mkdir(exist_ok=True, parents=True)
    for src, name in [(HERE/'vive_gif_images.h','vive_gif_images.h'),(HERE/'encode.inc','vive_gif_encode.inc'),
                      (AVUTIL/'encoder_planes.h','vive_gif_encoder_planes.h'),(HERE/'decode.inc','vive_gif_decode.inc'),
                      (AVUTIL/'decoder_planes.h','vive_gif_decoder_planes.h')]:
        copyfile(src,out/name)
    groups = [(HERE/file, names, ()) for file,names in (ENCODER | DECODER).items()]
    groups.extend((src, (name,), ()) for name,(src,_) in BORROWED.items())
    return archive_exports(out,native,runtime,cc,'vive_gif_images.h','libvive_gif_images.a',groups,
        flags=('-O3',),procedures={name:proc for name,(_,proc) in BORROWED.items()},
        value_roots=tuple(name for name in ENCODER_ROOTS if name not in ('gif_encoder_plane','gif_transform_row')) + DECODER['parse.vive'])
