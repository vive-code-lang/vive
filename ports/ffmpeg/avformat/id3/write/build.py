"""Build the ID3v2 writer used by libavformat."""
from pathlib import Path
import shutil
import subprocess
HERE=Path(__file__).resolve().parent
ENTRIES=tuple('id3_write_'+n for n in ('start','finish','entry','date','metadata','picture'))

def objects(out,native,cc,runtime,*,emitted=None,flags=()):
    inc=out/'include'; inc.mkdir(exist_ok=True,parents=True)
    shutil.copyfile(HERE/'api.h',inc/'vive_id3_writer.h')
    shutil.copyfile(HERE/'adapter.h',inc/'vive_id3_writer_adapter.h')
    gen=emitted or out/'id3_write'
    if not emitted:
        gen.mkdir(exist_ok=True)
        m=HERE/'writer.vive';pairs=[v for n in ENTRIES for v in (n,'vive_'+n)]
        subprocess.run([native,'export-many',m,gen,*pairs,'--trust-foreign-module',m],check=True)
    objs=[]
    for n in ENTRIES:
        obj=out/(n+'.o')
        subprocess.run([cc,'-std=c11','-O3','-fPIC',*flags,'-I',runtime,'-c',gen/('vive_'+n+'.c'),'-o',obj],check=True)
        objs.append(obj)
    return objs
