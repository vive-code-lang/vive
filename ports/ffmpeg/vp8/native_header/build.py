"""Build the registered VP8 picture-header decoder."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MODULES = {
    'frame': ('vp8_native_frame_tag', 'vp8_native_header_start', 'vp8_native_header_finish',
              'vp8_native_partitions'),
    'control': ('vp8_native_picture_control',),
    'quant': ('vp8_native_quant_refs',),
    'entropy': ('vp8_native_entropy_reset', 'vp8_native_entropy'),
}
ROOTS = tuple(name for names in MODULES.values() for name in names)


def library(output, compiler, cc, runtime):
    output.mkdir(parents=True, exist_ok=True)
    copyfile(HERE.parent / "native_cursor.h", output / "native_cursor.h")
    for header in HERE.glob('*.h'):
        copyfile(header, output / header.name)
    return archive_exports(output, compiler, runtime, cc, 'vp8_native_header_vive.h',
                           'libvive_vp8_native_header.a',
                           [(HERE / (module + '.vive'), names, ()) for module, names in MODULES.items()])
