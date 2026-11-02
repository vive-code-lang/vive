"""Install co-compiled checked roots beside a provider's private FFmpeg adapter."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from native_exports import export_arguments, export_sources


def archive_exports(directory: Path, native: Path, runtime: Path, cc: str, header: str,
                    library: str, groups, flags=(), *, procedures=None, value_roots=(), inline_private=()):
    """Build the external roots using exactly the declaring modules granted by each group."""
    objects = []
    for source, names, grants in groups:
        trust = [word for module in grants for word in ('--trust-foreign-module', module)]
        if source in inline_private:
            trust.append('--inline-private')
        for c in export_sources(native, directory, [(source, names)], procedures=procedures,
                                value_roots=value_roots, grants=trust):
            obj = c.with_suffix('.o')
            subprocess.run([cc, '-std=c11', '-O2', '-fPIC', *flags, '-I', runtime, '-include',
                            directory / header, '-c', c, '-o', obj], check=True)
            objects.append(obj)
    archive = directory / library
    with tempfile.TemporaryDirectory(dir=directory) as staging:
        fresh = Path(staging) / library
        subprocess.run(['ar', 'rcs', fresh, *objects], check=True)
        fresh.replace(archive)
    return archive


def embed_exports(adapter: Path, native: Path, runtime: Path, include_macro: str, header: str, groups,
                  *, procedures=None, value_roots=(), inline_private=()):
    directory = adapter.parent / (adapter.stem + '_exports')
    directory.mkdir(exist_ok=True)

    command = [native, 'export-local', '--host-prototypes']
    for index, (source, names, trusted) in enumerate(groups):
        if index:
            command.append('--from')
        command.append(source)
        command.extend(export_arguments(names, procedures or {}, value_roots))
        grants = (source,) if trusted is True else trusted or ()
        for module in grants:
            command.extend(('--trust-foreign-module', module))
        if source in inline_private:
            command.append('--inline-private')
    with (directory / 'checked.h').open('wb') as output:
        subprocess.run(command, stdout=output, check=True)
    pending = [directory / 'checked.h']
    installed = set()
    while pending:
        for name in re.findall(r'^#include "([^"/]+\.h)"', pending.pop().read_text(), re.MULTILINE):
            if name not in installed:
                installed.add(name)
                shutil.copyfile(runtime / name, directory / name)
                pending.append(directory / name)
    shutil.copyfile(Path(__file__).with_suffix('.h'), directory / 'local.h')
    body = adapter.read_text()
    adapter.write_text(f'#define VIVE_FFMPEG_HOST_HEADER <{header}>\n'
                       f'#define {include_macro} "{directory.name}/local.h"\n' + body)
