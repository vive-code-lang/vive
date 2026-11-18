"""Install co-compiled checked roots beside a provider's private FFmpeg adapter."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import tempfile

from native_exports import export_arguments, export_sources


def archive_exports(directory: Path, native: Path, runtime: Path, cc: str, header: str,
                    library: str, groups, flags=(), *, procedures=None, value_roots=(), asm_modules=None,
                    root_flags=None, jobs=1):
    """Build the external roots using exactly the declaring modules granted by each group."""
    def compile_group(group):
        source, names, grants = group
        objects = []
        trust = [word for module in grants for word in ('--trust-foreign-module', module)]
        for module in (asm_modules or {}).get(source, ()):
            trust.extend(('--trust-asm-module', module))
        for c in export_sources(native, directory, [(source, names)], procedures=procedures,
                                value_roots=value_roots, grants=trust):
            obj = c.with_suffix('.o')
            subprocess.run([cc, '-std=c11', '-O2', '-fPIC', *flags, *(root_flags or {}).get(c.stem, ()),
                            '-I', runtime, '-include',
                            directory / header, '-c', c, '-o', obj], check=True)
            objects.append(obj)
        return objects

    if jobs == 1:
        batches = map(compile_group, groups)
    else:
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            batches = pool.map(compile_group, groups)
    objects = [obj for batch in batches for obj in batch]
    archive = directory / library
    with tempfile.TemporaryDirectory(dir=directory) as staging:
        fresh = Path(staging) / library
        subprocess.run([*shlex.split(os.environ.get('AR', 'ar')), 'rcs', fresh, *objects], check=True)
        fresh.replace(archive)
    return archive


def embed_exports(adapter: Path, native: Path, runtime: Path, include_macro: str, header: str, groups,
                  *, procedures=None, value_roots=(), asm_modules=None):
    directory = adapter.parent / (adapter.stem + '_exports')
    directory.mkdir(exist_ok=True)
    for header_path in runtime.glob('*.h'):
        shutil.copyfile(header_path, directory / header_path.name)

    command = [native, 'export-local', '--host-prototypes']
    for index, (source, names, trusted) in enumerate(groups):
        if index:
            command.append('--from')
        command.append(source)
        command.extend(export_arguments(names, procedures or {}, value_roots))
        grants = (source,) if trusted is True else trusted or ()
        for module in grants:
            command.extend(('--trust-foreign-module', module))
        for module in (asm_modules or {}).get(source, ()):
            command.extend(('--trust-asm-module', module))
    with (directory / 'checked.h').open('wb') as output:
        subprocess.run(command, stdout=output, check=True)
    shutil.copyfile(Path(__file__).with_suffix('.h'), directory / 'local.h')
    body = adapter.read_text()
    adapter.write_text(f'#define VIVE_FFMPEG_HOST_HEADER "../{header}"\n'
                       f'#define {include_macro} "{directory.name}/local.h"\n' + body)
    return directory / "checked.h"


@dataclass(frozen=True)
class NativeLibrary:
    """One adapter's source declarations and both native delivery forms."""
    directory: Path
    header: str
    adapter: str
    macro: str
    archive: str
    groups: tuple
    value_roots: tuple = ()
    procedures: dict = field(default_factory=dict)
    host_headers: tuple[str, ...] = ()
    asm_modules: dict = field(default_factory=dict)

    def build(self, out, core, native, cc, local_exports=True, *, flags=()):
        out.mkdir(parents=True, exist_ok=True)
        for name in (self.header, *self.host_headers):
            shutil.copyfile(self.directory / name, out / name)
        adapter = out / self.adapter
        shutil.copyfile(self.directory / self.adapter, adapter)
        options = dict(procedures=self.procedures, value_roots=self.value_roots, asm_modules=self.asm_modules)
        if local_exports:
            embed_exports(adapter, native, core / 'runtime', self.macro, self.header, self.groups, **options)
        return archive_exports(out, native, core / 'runtime', cc, self.header,
                               self.archive, self.groups, flags, **options)

    def main(self, description):
        parser = argparse.ArgumentParser(description=description)
        parser.add_argument('output', type=Path)
        parser.add_argument('--core', type=Path, default=Path(__file__).resolve().parents[3] / 'core')
        parser.add_argument('--native', type=Path)
        parser.add_argument('--cc', default='clang')
        parser.add_argument('--local-exports', action=argparse.BooleanOptionalAction, default=True)
        args = parser.parse_args()
        print(self.build(args.output, args.core, args.native or args.core / '.lake/build/bin/nativeC',
                         args.cc, args.local_exports))
