"""Build the classic registered ProRes frame and slice decoder."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = 'prores_decoder_vive.h'
    for name in (header, 'prores_decoder_frame.h', 'prores_decoder_slice.h'):
        copyfile(HERE / name, out / name)
    values = ('prores_decode_profile', 'prores_slice_layout')
    driver = HERE / 'decoder.vive'
    groups = [(HERE / 'fields.vive', values, ()),
              (driver, ('prores_decode_frame',), (HERE / 'frame.vive', HERE / 'picture.vive', driver))]
    return archive_exports(out, native, runtime, cc, header, 'libvive_prores_decoder.a',
                           groups, value_roots=values, inline_private=(driver,), flags=('-O3',))
