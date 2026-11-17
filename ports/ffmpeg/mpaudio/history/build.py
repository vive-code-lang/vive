"""Compile the Layer III streaming reservoir and its native bitreader boundary."""
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ENTRIES = tuple('mpa_history_' + name for name in ('begin', 'switch', 'finish'))


def objects(out, native, cc, runtime, *, emitted=None, flags=()):
    include = out/'include'
    include.mkdir(exist_ok=True, parents=True)
    shutil.copyfile(HERE/'host.h', include/'vive_mpa_history.h')
    shutil.copyfile(HERE/'adapter.h', include/'vive_mpa_history_adapter.h')
    generated = emitted or out/'history'
    if not emitted:
        generated.mkdir(exist_ok=True)
        source = HERE/'history.vive'
        names = [arg for name in ENTRIES for arg in (name, 'vive_'+name)]
        subprocess.run([native, 'export-many', source, generated, *names,
                        '--trust-foreign-module', source], check=True)
    sources = [generated/('vive_'+name+'.c') for name in ENTRIES] + [HERE/'host.c']
    units = []
    for source in sources:
        obj = out/('mpa_history_'+source.stem+'.o')
        subprocess.run([cc, '-std=c11', '-O3', '-fPIC', *flags, '-I', runtime,
                        '-c', source, '-o', obj], check=True)
        units.append(obj)
    return units
