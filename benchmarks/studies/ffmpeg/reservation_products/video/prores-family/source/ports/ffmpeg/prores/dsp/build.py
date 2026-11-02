"""Build the checked ProRes inverse transform and sample writers for the FFmpeg DSP registration."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('prores_dsp_window', 'prores_dsp_transform', 'prores_dsp_write', 'prores_dsp_write_alias')

def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = 'prores_dsp_vive.h'
    copyfile(HERE / header, out / header)
    copyfile(HERE / 'adapter.h', out / 'prores_dsp_adapter.h')
    idct = HERE / 'idct.vive'
    pixels = HERE / 'pixels.vive'
    return archive_exports(out, compiler, runtime, cc, header, 'libvive_prores_dsp.a',
                           [(idct, ('prores_dsp_transform',), ()),
                            (pixels, ('prores_dsp_window', 'prores_dsp_write', 'prores_dsp_write_alias'), ())],
                           inline_private=(idct, pixels))
