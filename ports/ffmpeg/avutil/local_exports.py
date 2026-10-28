"""Install co-compiled checked roots beside a provider's private FFmpeg adapter."""
from pathlib import Path
import shutil
import subprocess


def archive_exports(directory: Path, native: Path, runtime: Path, cc: str, header: str,
                    library: str, groups, flags=()):
    """Build the external roots using exactly the declaring modules granted by each group."""
    objects = []
    for source, names, grants in groups:
        trust = [word for module in grants for word in ('--trust-foreign-module', module)]
        for name in names:
            c, obj = directory / (name + '.c'), directory / (name + '.o')
            with c.open('w') as output:
                subprocess.run([native, 'export', source, name, 'vive_' + name, *trust],
                               check=True, stdout=output)
            subprocess.run([cc, '-std=c11', '-O2', '-fPIC', *flags, '-I', runtime, '-include',
                            directory / header, '-c', c, '-o', obj], check=True)
            objects.append(obj)
    archive = directory / library
    subprocess.run(['ar', 'rcs', archive, *objects], check=True)
    return archive


def embed_exports(adapter: Path, native: Path, runtime: Path, include_macro: str, header: str, groups):
    directory = adapter.parent / (adapter.stem + '_exports')
    directory.mkdir(exist_ok=True)
    for name in ('values.h', 'allocation.h'):
        shutil.copyfile(runtime / name, directory / name)

    command = [native, 'export-local', '--host-prototypes']
    for index, (source, names, trusted) in enumerate(groups):
        if index:
            command.append('--from')
        command.append(source)
        for name in names:
            command.extend((name, 'vive_' + name))
        grants = (source,) if trusted is True else trusted or ()
        for module in grants:
            command.extend(('--trust-foreign-module', module))
    with (directory / 'checked.h').open('wb') as output:
        subprocess.run(command, stdout=output, check=True)
    shutil.copyfile(Path(__file__).with_suffix('.h'), directory / 'local.h')
    body = adapter.read_text()
    adapter.write_text(f'#define VIVE_FFMPEG_HOST_HEADER <{header}>\n'
                       f'#define {include_macro} "{directory.name}/local.h"\n' + body)
