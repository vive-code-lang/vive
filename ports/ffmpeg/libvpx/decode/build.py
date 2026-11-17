from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports

PICTURES = ('libvpx_image_format',)
DECODE = ('libvpx_decoder_open', 'libvpx_decoder_close', 'libvpx_decoder_buffer', 'libvpx_decode_packet')
ROOTS = PICTURES + DECODE

def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header, out / header.name)
    copyfile(HERE.parent / 'image_formats.h', out / 'image_formats.h')
    source = HERE / 'decoder.vive'
    return archive_exports(out, compiler, runtime, cc, 'vive_libvpx_decode.h', 'libvive_libvpx_decode.a',
                           [(HERE / 'image.vive', PICTURES, ()), (source, DECODE, (source,))])
