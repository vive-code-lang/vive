"""Compile the registered PNG/APNG encoder workers."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
EXPORTS = {
    PORT / 'png_encode.vive': ('png_encode_pass', 'png_encode_strided_row'),
    HERE / 'packet.vive': ('png_registered_compressed', 'png_registered_frame_control'),
    HERE / 'inverse.vive': ('png_registered_inverse',),
    PORT / 'avutil/encoder_planes.vive': ('png_registered_readable',),
}
ROOTS = tuple(name for group in EXPORTS.values() for name in group)

def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for file, name in [(HERE / 'encoder.h', 'vive_png_encoder.h'),
                       (HERE / 'encode.inc', 'vive_png_encode.inc'),
                       (PORT / 'avutil/encoder_planes.h', 'vive_png_encoder_planes.h')]:
        copyfile(file, out / name)
    return archive_exports(out, native, runtime, cc, 'vive_png_encoder.h', 'libvive_png_encoder.a',
                           [(src, roots, ()) for src, roots in EXPORTS.items()],
                           procedures={'png_registered_readable': 'encoder_readable_plane'},
                           value_roots=tuple(n for n in ROOTS if n != 'png_registered_readable'))
