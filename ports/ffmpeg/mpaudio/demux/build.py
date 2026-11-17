"""Build the registered MP2/MP3 demuxer and its AVIO bindings."""
from pathlib import Path
import shutil
import subprocess

from ports.ffmpeg.mpaudio.header.build import TRACE_GRANT, EVENT_HEADER, install_observer

HERE = Path(__file__).resolve().parent
ENTRIES = ('mpa_demux_probe', 'mpa_demux_open', 'mpa_demux_packet', 'mpa_demux_seek', 'mpa_demux_vbr_tags')


def objects(out, native, cc, runtime, *, emitted=None):
    include, work = out / 'include', emitted or out / 'demux'
    for directory in (include, work):
        directory.mkdir(parents=True, exist_ok=True)
    install_observer(include)
    shutil.copyfile(HERE / 'adapter.h', include / 'vive_mpa_demux.h')
    shutil.copyfile(HERE / 'demux_api.h', include / 'demux_api.h')
    shutil.copyfile(HERE/'tags/tags.h', include/'vive_mpa_demux_tags.h')
    shutil.copyfile(HERE/'tags/api.h', include/'vive_mpa_demux_tag_api.h')
    products = []
    for module, roots in [('probe', ENTRIES[:1]), ('transport', ENTRIES[1:4]), ('tags/tags', ENTRIES[4:])]:
        source = HERE / (module + '.vive')
        if not emitted:
            exports = [word for name in roots for word in (name, 'vive_' + name)]
            grants = ['--trust-foreign-module', source] if module != 'probe' else []
            subprocess.run([native, 'export-many', source, work, *exports, *grants, *TRACE_GRANT], check=True)
        for name in roots:
            c = work / ('vive_' + name + '.c')
            obj = out / (name + '.o')
            subprocess.run([cc, '-std=c11', '-O3', '-fPIC', '-I', runtime, *EVENT_HEADER, '-c', c, '-o', obj], check=True)
            products.append(obj)
    return products
