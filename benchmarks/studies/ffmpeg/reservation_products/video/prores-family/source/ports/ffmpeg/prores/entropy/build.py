"""Build the checked DC and AC coefficient readers for the classic ProRes decoder."""
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports, embed_exports

ROOTS = ('prores_dc_coefficients', 'prores_ac_coefficients')

def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = 'prores_coefficients_vive.h'
    shutil.copyfile(HERE / header, out / header)
    adapter = out / 'prores_coefficients.h'
    shutil.copyfile(HERE / adapter.name, adapter)
    source = HERE / 'coefficients.vive'
    groups = [(source, ROOTS, ())]
    embed_exports(adapter, compiler, runtime, 'VIVE_PRORES_COEFFICIENTS_LOCAL', header,
                  groups, inline_private=(source,))
    return archive_exports(out, compiler, runtime, cc, header, 'libvive_prores_coefficients.a',
                           groups, inline_private=(source,))
