"""Compile the registered MP3 muxer controllers and seek-table workers."""
from pathlib import Path
import shutil
import subprocess

from ports.ffmpeg.mpaudio.header.build import TRACE_GRANT, EVENT_HEADER, install_observer

HERE = Path(__file__).resolve().parent
MODULES = {'mux': ('init','query','header','packet','trailer','id3v1'),
           'xing': ('xing_plan','xing_header','xing_add','xing_finish'),
           'packet': ('inspect','gapless')}
ENTRIES = tuple('mpa_mux_'+name for members in MODULES.values() for name in members)


def objects(out, native, cc, runtime, *, emitted=None):
    include = out/'include'
    include.mkdir(exist_ok=True,parents=True)
    install_observer(include)
    shutil.copyfile(HERE/'api.h',include/'vive_mpa_mux.h')
    shutil.copyfile(HERE/'adapter.h',include/'vive_mpa_mux_adapter.h')
    shutil.copyfile(HERE.parent/'header/fields.h',include/'vive_mpa_header_fields.h')
    shutil.copyfile(HERE.parent/'adapter_vive.h',include/'vive_mpaudio.h')
    generated = emitted or out/'mux'
    if not emitted:
        generated.mkdir(exist_ok=True)
        for stem, entries in MODULES.items():
            module=HERE/(stem+'.vive')
            pairs=[arg for name in entries for arg in ('mpa_mux_'+name,'vive_mpa_mux_'+name)]
            grants=['--trust-foreign-module',module] if stem in ('mux','xing') else []
            subprocess.run([native,'export-many',module,generated,*pairs,*grants,*TRACE_GRANT],check=True)
    objects=[]
    for proc in ENTRIES:
        obj=out/(proc+'.o')
        subprocess.run([cc,'-std=c11','-O3','-fPIC','-I',runtime,*EVENT_HEADER,'-c',generated/('vive_'+proc+'.c'),'-o',obj],check=True)
        objects.append(obj)
    return objects
