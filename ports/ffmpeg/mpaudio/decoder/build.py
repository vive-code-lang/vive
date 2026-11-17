"""Compile the MPEG frame controller and its fixed/float descriptor interface."""
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ENTRIES = tuple('mpa_decoder_' + name for name in ('open', 'flush', 'frame'))


def objects(out, native, cc, runtime, *, emitted=None, flags=()):
    include = out/'include'
    include.mkdir(exist_ok=True, parents=True)
    shutil.copyfile(HERE/'host.h', include/'vive_mpa_decoder.h')
    shutil.copyfile(HERE/'adapter.h', include/'vive_mpa_decoder_adapter.h')
    generated = emitted or out/'decoder'
    if not emitted:
        generated.mkdir(exist_ok=True)
        source = HERE/'decode.vive'
        names = [arg for n in ENTRIES for arg in (n, 'vive_'+n)]
        subprocess.run([native, 'export-many', source, generated, *names,
                        '--trust-foreign-module', source], check=True)
    sources = [generated/('vive_'+name+'.c') for name in ENTRIES] + [HERE/'host.c']
    units = []
    for source in sources:
        obj = out/('mpa_decoder_'+source.stem+'.o')
        subprocess.run([cc, '-std=c11', '-O3', '-fPIC', *flags, '-I', runtime,
                        '-c', source, '-o', obj], check=True)
        units.append(obj)
    return units
