"""Build the shared Layer III granule scheduler and its private decoder adapter."""
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ENTRY = 'mpa_entropy_granule'


def objects(out, native, cc, runtime, *, emitted=None, flags=()):
    inc = out / 'include'
    inc.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE/'host.h', inc/'vive_mpa_entropy.h')
    shutil.copyfile(HERE/'adapter.h', inc/'vive_mpa_entropy_adapter.h')
    generated = emitted or out/'entropy'
    if not emitted:
        generated.mkdir(exist_ok=True)
        module = HERE/'granule.vive'
        subprocess.run([native, 'export-many', module, generated, ENTRY, 'vive_'+ENTRY,
                        '--trust-foreign-module', module], check=True)
    units = []
    for source in (generated/('vive_'+ENTRY+'.c'), HERE/'host.c'):
        obj = out/('mpa_entropy_'+source.stem+'.o')
        subprocess.run([cc, '-std=c11', '-O3', '-fPIC', *flags, '-I', runtime,
                        '-c', source, '-o', obj], check=True)
        units.append(obj)
    return units
