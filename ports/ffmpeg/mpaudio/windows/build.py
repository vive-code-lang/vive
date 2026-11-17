"""Build the shared scalar and vector window constructors."""
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ENTRIES = ('mpa_windows_mdct', 'mpa_windows_synthesis', 'mpa_windows_packed')


def objects(out, native, cc, runtime, *, emitted=None, flags=()):
    out.mkdir(exist_ok=True, parents=True)
    include = out/'include'
    include.mkdir(exist_ok=True)
    shutil.copyfile(HERE/'windows.h', include/'vive_mpa_windows.h')
    generated = emitted or out/'windows'
    if not emitted:
        generated.mkdir(exist_ok=True)
        source = HERE/'tables.vive'
        names = [arg for name in ENTRIES for arg in (name, 'vive_'+name)]
        subprocess.run([native, 'export-many', source, generated, *names,
                        '--trust-foreign-module', source], check=True)
    products = []
    for name in ENTRIES:
        obj = out/(name+'.o')
        subprocess.run([cc, '-std=c11', '-O3', '-fPIC', *flags, '-I', runtime,
                        '-c', generated/('vive_'+name+'.c'), '-o', obj], check=True)
        products.append(obj)
    return products
