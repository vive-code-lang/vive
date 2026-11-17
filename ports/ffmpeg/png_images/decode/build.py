"""Build the registered native PNG/APNG decoding workers."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
CANVAS = ('png_registered_unpack', 'png_registered_palette_rgba', 'png_registered_transparency',
          'png_registered_delta', 'png_registered_layer', 'png_registered_clear_rect')
CHUNKS = ('png_registered_palette', 'png_registered_trns', 'png_registered_frame_box')
WIRE = ('png_registered_signature','png_registered_wire','png_registered_end_packet','png_registered_header',
        'png_registered_density','png_registered_significant','png_registered_image_layout',
        'png_registered_chromaticity','png_registered_mastering','png_registered_light',
        'png_registered_cicp','png_registered_gamma','png_registered_color_fields',
        'png_registered_previous_mode','png_registered_damage')
TEXT = ('png_registered_text_header','png_registered_latin_size','png_registered_latin_text',
        'png_registered_exif_hex_header','png_registered_exif_hex','png_registered_icc_header')
EXPORTS = {
    HERE/'wire.vive': WIRE,
    HERE/'text.vive': TEXT,
    HERE/'canvas.vive': CANVAS,
    HERE/'raster.vive': ('png_registered_adam_cursor','png_registered_adam_scatter','png_registered_deloco'),
    PORT/'png.vive': ('png_unfilter','png_unfilter_inplace'),
    HERE/'chunks.vive': CHUNKS,
    PORT/'avutil/decoder_planes.vive': ('png_decoder_writable',),
    PORT/'avutil/encoder_planes.vive': ('png_decoder_readable',),
}
ROOTS = tuple(name for group in EXPORTS.values() for name in group)

def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for source, dest in [(HERE/'decoder.h','vive_png_decoder.h'),(HERE/'decode.inc','vive_png_decode.inc'),
                         (HERE/'raster.inc','vive_png_raster.inc'),(HERE/'metadata.inc','vive_png_metadata.inc'),
                         (PORT/'avutil/decoder_planes.h','vive_png_decoder_planes.h'),
                         (PORT/'avutil/encoder_planes.h','vive_png_previous_planes.h')]:
        copyfile(source, out/dest)
    return archive_exports(out, native, runtime, cc, 'vive_png_decoder.h', 'libvive_png_decoder.a',
                           [(src, names, ()) for src,names in EXPORTS.items()],
                           procedures={'png_decoder_writable':'decoder_writable_plane',
                                       'png_decoder_readable':'encoder_readable_plane'},
                           value_roots=('png_registered_frame_box','png_registered_adam_cursor',*WIRE,
                                        'png_registered_text_header','png_registered_latin_size',
                                        'png_registered_exif_hex_header','png_registered_icc_header'))
