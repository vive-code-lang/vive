"""Build the checked GIF and TIFF LZW provider."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent

def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / 'vive_lzw.h', out / 'vive_lzw.h')
    read = HERE / 'decode.vive'
    write = HERE / 'encode.vive'
    groups = [(read, ('lzw_decode_init', 'lzw_decode', 'lzw_decode_tail'), ()),
              (write, ('lzw_encode_init', 'lzw_encode', 'lzw_encode_flush'), ())]
    return archive_exports(out, native, runtime, cc, 'vive_lzw.h', 'libvive_lzw.a', groups,
                           flags=('-O3',), value_roots=('lzw_decode', 'lzw_decode_tail', 'lzw_encode', 'lzw_encode_flush'))
