"""Add the ADU and MP3on4 packet controllers to the MPEG audio provider."""
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ENTRIES = tuple('mpa_adu_' + name for name in ('open', 'flush', 'single', 'group'))


def objects(out, native, cc, runtime, *, emitted=None, cflags=()):
    include = out / 'include'
    include.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / 'host.h', include / 'vive_mpa_packet_host.h')
    shutil.copyfile(HERE / 'adapter.h', include / 'vive_mpa_adu_adapter.h')
    generated = emitted or out / 'adu'
    if not emitted:
        generated.mkdir(exist_ok=True)
        source = HERE / 'transport.vive'
        pairs = [arg for name in ENTRIES for arg in (name, 'vive_' + name)]
        subprocess.run([native, 'export-many', source, generated, *pairs,
                        '--trust-foreign-module', source], check=True)
    sources = [generated / ('vive_' + name + '.c') for name in ENTRIES] + [HERE / 'host.c']
    objects = []
    for source in sources:
        obj = out / ('mpa_adu_' + source.stem + '.o')
        subprocess.run([cc, '-std=c11', '-O3', '-fPIC', *cflags, '-I', runtime, '-c', source, '-o', obj],
                       check=True)
        objects.append(obj)
    return objects
