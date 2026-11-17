"""Build the registered MP2/MP3 demuxer and its AVIO bindings."""
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ENTRIES = ('mpa_demux_probe', 'mpa_demux_open', 'mpa_demux_packet', 'mpa_demux_seek')


def objects(out, native, cc, runtime, *, emitted=None):
    include, work = out / 'include', emitted or out / 'demux'
    for directory in (include, work):
        directory.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / 'adapter.h', include / 'vive_mpa_demux.h')
    shutil.copyfile(HERE / 'demux_api.h', include / 'demux_api.h')
    products = []
    for module, roots in [('probe', ENTRIES[:1]), ('transport', ENTRIES[1:])]:
        source = HERE / (module + '.vive')
        if not emitted:
            exports = [word for name in roots for word in (name, 'vive_' + name)]
            grants = ['--trust-foreign-module', source] if module == 'transport' else []
            subprocess.run([native, 'export-many', source, work, *exports, *grants], check=True)
        for name in roots:
            c = work / ('vive_' + name + '.c')
            obj = out / (name + '.o')
            subprocess.run([cc, '-std=c11', '-O3', '-fPIC', '-I', runtime, '-c', c, '-o', obj], check=True)
            products.append(obj)
    return products
