"""Emit a registered port from its checked source and compile the resulting archive."""
import os
from pathlib import Path
import sys
import tempfile

from reservation_products.sdk import command


def checked_archive(args, project, out, port, *, runtime=None):
    out.mkdir(parents=True, exist_ok=True)
    script = (f'from {port}.build import library\n'
              'from pathlib import Path\nimport sys\n'
              'library(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3], Path(sys.argv[4]))')
    env = os.environ | {'PYTHONPATH': str(project/'ports/ffmpeg'), 'VIVE_STDLIB': str(project/'core/std')}
    command([sys.executable, '-c', script, out, args.native_c, args.cc, runtime or project/'core/runtime'],
            project/'core', out/'build.log', env)
    return out/('libvive_'+port+'.a')


def compile_sources(cc, runtime, out, spec):
    port = spec['port']
    header = spec.get('header', 'vive_'+port+'.h')
    archive = out/spec.get('archive', 'libvive_'+port+'.a')
    for name in spec['objects']:
        obj = out/name
        command([cc, '-std=c11', '-O2', '-fPIC', *spec['flags'], '-I', runtime,
                 '-include', out/header, '-c', obj.with_suffix('.c'), '-o', obj], out, out/'build.log')
    with tempfile.TemporaryDirectory(dir=out) as temp:
        fresh = Path(temp)/archive.name
        command(['ar', 'rcs', fresh, *spec['objects']], out, out/'build.log')
        fresh.replace(archive)
    return archive
