"""Export an optional MPEG encoder wrapper without linking its vendor library."""
from pathlib import Path
import shutil
import subprocess

from ..header.build import EVENT_HEADER, TRACE_GRANT, install_observer


def wrapper_objects(out, source, roots, native, cc, runtime, *, grants=(), observe_headers=False, emitted=None):
    name = source.parent.name
    include, generated = out/'include', emitted or out/name
    include.mkdir(parents=True, exist_ok=True)
    generated.mkdir(parents=True, exist_ok=True)
    if observe_headers:
        install_observer(include)
    for stem in ('adapter', 'api'):
        shutil.copyfile(source.with_name(stem+'.h'), include/f'vive_mpa_{name}_{stem}.h')
    if not emitted:
        entries = [word for root in roots for word in (root, 'vive_'+root)]
        trusted = [word for module in (source, *grants) for word in ('--trust-foreign-module', module)]
        if observe_headers:
            trusted.extend(TRACE_GRANT)
        subprocess.run([native, 'export-many', source, generated, *entries, *trusted], check=True)
    event_header = EVENT_HEADER if observe_headers else ()
    objects = []
    for root in roots:
        path = generated/('vive_'+root+'.c')
        obj = out/(root+'.o')
        subprocess.run([cc, '-O2', '-std=c11', '-fPIC', '-fno-fast-math', '-frounding-math', '-ffp-contract=off',
                        '-I', runtime, *event_header, '-include', include/f'vive_mpa_{name}_api.h', '-c', path, '-o', obj], check=True)
        objects.append(obj)
    return objects
