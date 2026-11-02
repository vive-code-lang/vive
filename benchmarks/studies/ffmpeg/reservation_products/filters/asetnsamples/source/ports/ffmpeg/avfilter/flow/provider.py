"""Install checked one-input filter callbacks and their FFmpeg link primitives."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports, embed_exports

HERE = Path(__file__).resolve().parent

def link_library(out, native, cc, runtime, source, local, archived, *, frames=False):
    name = source.stem
    include = out / 'include'
    include.mkdir(parents=True, exist_ok=True)
    header = f'vive_{name}.h'
    adapter = f'{name}_adapter.h'
    for filename in (header, adapter):
        copyfile(source.with_name(filename), include / filename)
    modules = ('link_status', 'link_frames') if frames else ('link_status',)
    for module in modules:
        copyfile(HERE / (module + '.h'), include / ('vive_' + module + '.h'))
    grants = (source, *(HERE / (module + '.vive') for module in modules))
    embed_exports(include / adapter, native, runtime, f'VIVE_{name.upper()}_BODY', header,
                  [(source, local, grants)])
    return archive_exports(out, native, runtime, cc, 'include/' + header, f'libvive_{name}.a',
                           [(source, archived, grants)])
