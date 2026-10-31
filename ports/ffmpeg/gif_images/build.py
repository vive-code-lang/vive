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

def library(out,native,cc,runtime):
    out.mkdir(exist_ok=True, parents=True)
    for src, name in [(HERE/'vive_gif_images.h','vive_gif_images.h'),(HERE/'encode.inc','vive_gif_encode.inc'),
                      (AVUTIL/'encoder_planes.h','vive_gif_encoder_planes.h')]:
        copyfile(src,out/name)
    groups = [(HERE/file, names, ()) for file,names in ENCODER.items()]
    groups.append((AVUTIL/'encoder_planes.vive', ('gif_encoder_plane',), ()))
    return archive_exports(out,native,runtime,cc,'vive_gif_images.h','libvive_gif_images.a',groups,
        flags=('-O3',),procedures={'gif_encoder_plane':'encoder_readable_plane'},
        value_roots=tuple(name for name in ENCODER_ROOTS if name not in ('gif_encoder_plane','gif_transform_row')))
