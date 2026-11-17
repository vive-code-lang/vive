"""Build MPEG Layer I/II subband workers and install their libavcodec ABI."""
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent


def objects(out, native, core, cc, *, runtime=None):
    include = out / 'include'
    include.mkdir(exist_ok=True, parents=True)
    for name in ('layers_api.h', 'layers_adapter.h'):
        shutil.copyfile(HERE / name, include / name)
    work = out / 'layers'
    work.mkdir(exist_ok=True)
    compiled = []
    numeric = HERE.parents[3] / 'core/std/ambient_f32.vive'
    for filename, entries, grants in (
        ('header.vive', ('mpa_layer_plan',), ()),
        ('samples.vive', ('mpa_layer_factors', 'mpa_layer_samples'), ('--trust-foreign-module', numeric)),
    ):
        roots = [arg for name in entries for arg in (name, 'vive_' + name)]
        subprocess.run([native, 'export-many', HERE / filename, work, *roots, *grants], check=True)
        for name in entries:
            path = work / ('vive_' + name + '.c')
            obj = path.with_suffix('.o')
            subprocess.run([cc, '-std=c11', '-O2', '-fPIC', '-fno-fast-math', '-frounding-math',
                            '-ffp-contract=off', '-I', runtime or core / 'runtime',
                            '-c', path, '-o', obj], check=True)
            compiled.append(obj)
    return compiled
