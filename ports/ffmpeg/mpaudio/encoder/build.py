"""Compile the two built-in MPEG Layer II encoder profiles."""
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ENCODER = ('mpa_encode_format', 'mpa_encode_tables', 'mp2_filter_channel', 'mpa_encode_prepare', 'mpa_encode_packet')


def objects(out, native, core, cc, *, runtime=None):
    include, work = out / 'include', out / 'encoder'
    include.mkdir(exist_ok=True, parents=True)
    work.mkdir(exist_ok=True)
    for source, name in [('adapter.h', 'vive_mpa_encoder.h'), ('encoder_api.h', 'encoder_api.h'),
                         ('filter/filter.h', 'vive_mp2_filter.h')]:
        shutil.copyfile(HERE / source, include / name)
    std = HERE.parents[3] / 'core/std'
    products = []
    for path, names, trusted in [
        ('plan.vive', ENCODER[:2], [HERE / 'plan.vive', std / 'ambient_f32.vive', std / 'ambient_f64.vive']),
        ('filter/filter.vive', ENCODER[2:3], []),
        ('allocation.vive', ENCODER[3:4], []),
        ('packet.vive', ENCODER[4:], [std / 'ambient_f32.vive', std / 'ambient_f64.vive']),
    ]:
        entries = [arg for name in names for arg in (name, 'vive_' + name)]
        grants = [arg for module in trusted for arg in ('--trust-foreign-module', module)]
        subprocess.run([native, 'export-many', HERE / path, work, *entries, *grants], check=True)
        for name in names:
            source = work / ('vive_' + name + '.c')
            obj = source.with_suffix('.o')
            subprocess.run([cc, '-std=c11', '-O2', '-fPIC', '-fno-fast-math', '-frounding-math',
                            '-ffp-contract=off', '-I', runtime or core / 'runtime',
                            '-c', source, '-o', obj], check=True)
            products.append(obj)
    return products
