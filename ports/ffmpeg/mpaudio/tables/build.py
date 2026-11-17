"""Compile the MPEG decoder's first-use codebooks and numeric tables."""
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
COMMON = ('mpa_table_common', 'mpa_table_escape')
PROFILE = ('mpa_table_small', 'mpa_table_intensity')


def objects(out, native, core, cc, *, runtime=None):
    include, work = out / 'include', out / 'tables'
    include.mkdir(exist_ok=True, parents=True)
    work.mkdir(exist_ok=True)
    for header in ('tables_api.h', 'common_adapter.h'):
        shutil.copyfile(HERE / header, include / header)
    result = []
    for name, entries, std in [('common', ('mpa_table_common',), ()),
                               ('requant', ('mpa_table_escape', *PROFILE), ('ambient_f32', 'ambient_f64'))]:
        source = HERE / (name + '.vive')
        symbols = [arg for entry in entries for arg in (entry, 'vive_' + entry)]
        grants = [arg for unit in (source, *(HERE.parents[3] / 'core/std' / (mod + '.vive') for mod in std))
                  for arg in ('--trust-foreign-module', unit)]
        subprocess.run([native, 'export-many', source, work, *symbols, *grants], check=True)
        for entry in entries:
            unit = work / ('vive_' + entry + '.c')
            obj = unit.with_suffix('.o')
            subprocess.run([cc, '-std=c11', '-O2', '-fPIC', '-fno-fast-math', '-frounding-math',
                            '-ffp-contract=off', '-I', runtime or core / 'runtime',
                            '-c', unit, '-o', obj], check=True)
            result.append(obj)
    return result
