"""Build the ID3v2 extra-record readers, list consumers, and resource destructors."""
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ENTRIES = tuple('id3_extra_'+suffix for suffix in ('kind','mime','trim','release','read','escape','walk'))


def objects(out, native, cc, runtime, *, emitted=None, flags=()):
    inc = out/'include'
    inc.mkdir(parents=True, exist_ok=True)
    for name, installed in [('host.h','vive_id3_extra.h'),('adapter.h','vive_id3_extra_adapter.h')]:
        shutil.copyfile(HERE/name, inc/installed)
    generated = emitted or out/'id3-extra'
    if emitted is None:
        module = HERE/'records.vive'
        generated.mkdir(exist_ok=True)
        names = [n for entry in ENTRIES for n in (entry, 'vive_'+entry)]
        subprocess.run([native,'export-many',module,generated,*names,'--trust-foreign-module',module],check=True)
    units = []
    for entry in ENTRIES:
        source = generated/('vive_'+entry+'.c')
        obj = out/(entry+'.o')
        subprocess.run([cc,'-std=c11','-O3','-fPIC',*flags,'-I',runtime,
                        '-include',inc/'vive_id3_extra.h','-c',source,'-o',obj],check=True)
        units.append(obj)
    return units
