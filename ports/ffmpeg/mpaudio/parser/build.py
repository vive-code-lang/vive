"""Build the MPEG audio parser state machine for libavcodec."""
from pathlib import Path
import shutil
import subprocess

from ports.ffmpeg.mpaudio.header.build import TRACE_GRANT, EVENT_HEADER, install_observer

HERE = Path(__file__).resolve().parent
PARSER = ('mpa_parse_scan', 'mpa_parse_keep')
AHX = ('mpa_parse_ahx',)


def objects(out, native, core, cc, *, runtime=None):
    include, work = out/'include', out/'parser'
    include.mkdir(exist_ok=True, parents=True)
    install_observer(include)
    work.mkdir(exist_ok=True)
    shutil.copyfile(HERE/'adapter.h', include/'vive_mpa_parser.h')
    shutil.copyfile(HERE/'parser_api.h', include/'parser_api.h')
    shutil.copyfile(HERE/'ahx_adapter.h', include/'vive_mpa_ahx_parser.h')
    products = []
    for module, entries in [('parser', PARSER), ('ahx', AHX)]:
        names = [arg for entry in entries for arg in (entry, 'vive_' + entry)]
        subprocess.run([native, 'export-many', HERE/(module+'.vive'), work, *names, *TRACE_GRANT], check=True)
        for entry in entries:
            src = work/('vive_' + entry + '.c')
            obj = src.with_suffix('.o')
            subprocess.run([cc, '-std=c11', '-O2', '-fPIC', '-I', runtime or core/'runtime',
                            *EVENT_HEADER, '-c', src, '-o', obj], check=True)
            products.append(obj)
    return products
