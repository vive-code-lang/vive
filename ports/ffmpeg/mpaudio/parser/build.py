"""Build the MPEG audio parser state machine for libavcodec."""
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
PARSER = ('mpa_parse_scan', 'mpa_parse_keep')


def objects(out, native, core, cc, *, runtime=None):
    include, work = out/'include', out/'parser'
    include.mkdir(exist_ok=True, parents=True)
    work.mkdir(exist_ok=True)
    shutil.copyfile(HERE/'adapter.h', include/'vive_mpa_parser.h')
    shutil.copyfile(HERE/'parser_api.h', include/'parser_api.h')
    names = [arg for entry in PARSER for arg in (entry, 'vive_' + entry)]
    subprocess.run([native, 'export-many', HERE/'parser.vive', work, *names], check=True)
    products = []
    for entry in PARSER:
        src = work/('vive_' + entry + '.c')
        obj = src.with_suffix('.o')
        subprocess.run([cc, '-std=c11', '-O2', '-fPIC', '-I', runtime or core/'runtime',
                        '-c', src, '-o', obj], check=True)
        products.append(obj)
    return products
