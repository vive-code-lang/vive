"""Install co-compiled checked roots beside a provider's private FFmpeg adapter."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from functools import cache
import json
from pathlib import Path
import subprocess

from native_exports import export_arguments, export_interface, export_sources
from native_artifacts import export_local, publish_header
from native_build_inputs import locked, publish_if_changed, stamp
from native_objects import assemble_archive, compile_object


def _module_flags(source, grants, asm_modules, c_hosts):
    modules = (source,) if grants is True else grants or ()
    flags = [arg for module in modules for arg in ('--trust-foreign-module', module)]
    for module in (asm_modules or {}).get(source, ()):
        flags.extend(('--trust-asm-module', module))
    if host := (c_hosts or {}).get(source):
        flags.extend(('--c-host', host))
    return flags


def archive_exports(directory: Path, native: Path, runtime: Path, cc: str, header: str | None,
                    library: str, groups, flags=(), *, procedures=None, value_roots=(), asm_modules=None,
                    root_flags=None, jobs=1, incremental=False, generated_header=False, c_hosts=None, headers=()):
    """Build an archive from checked groups. Fresh exports support frozen compiler studies.

    Declaring installed headers selects incremental delivery.
    Incremental consumers reuse unchanged files and get a compiler interface per group.
    With generated_header, combine the entry and provider declarations in header.
    Use names=None for all public concrete procedures in a module.
    """
    directory.mkdir(parents=True, exist_ok=True)
    headers = tuple(headers)
    for source in headers:
        publish_if_changed(directory / source.name, source.read_bytes())
    groups = list(groups)
    incremental = incremental or bool(headers) or generated_header or any(names is None for _, names, _ in groups)
    archive = directory / library
    lookup = cache(stamp)

    def emit(group):
        source, names, grants = group
        trust = _module_flags(source, grants, asm_modules, c_hosts)
        options = dict(procedures=procedures, value_roots=value_roots, grants=trust)
        if incremental:
            info = export_interface(native, directory, source, names, **options)
            files = [(root['symbol'], directory / file)
                     for root in info['exports'] for file in root['files'] if file.endswith('.c')]
            return files, info
        sources = export_sources(native, directory, [(source, names)], **options)
        return [('vive_' + c.stem, c) for c in sources], None

    def compile_root(item):
        symbol, c = item
        name = symbol.removeprefix('vive_')
        options = ['-std=c11', '-O2', '-fPIC', *flags, *(root_flags or {}).get(name, ()), '-I', runtime]
        include = symbol + '.abi.h' if generated_header else header
        if include:
            options.extend(['-include', directory / include])
        obj = c.with_suffix('.o')
        compile_object(c, obj, cc, options, lookup=lookup)
        return obj

    with locked(archive), ThreadPoolExecutor(max_workers=jobs) as pool:
        dispatch = map if jobs == 1 else pool.map
        batches = list(dispatch(emit, groups))
        files = [file for sources, _ in batches for file in sources]
        objects = list(dispatch(compile_root, files))
        assemble_archive(archive, objects)
        if generated_header:
            publish_header(directory, header, (symbol for symbol, _ in files))
        if incremental:
            metadata = dict(archive=library, groups=[info for _, info in batches])
            publish_if_changed(directory / (library + '.interface.json'),
                               json.dumps(metadata).encode() + b'\n')
    return archive


def embed_exports(adapter: Path, native: Path, runtime: Path, include_macro: str, header: str, groups,
                  *, procedures=None, value_roots=(), asm_modules=None, c_hosts=None,
                  generated_header=False, incremental=False, template=None):
    directory = adapter.parent / (adapter.stem + '_exports')
    directory.mkdir(exist_ok=True)
    for path in runtime.glob('*.h'):
        publish_if_changed(directory / path.name, path.read_bytes())

    arguments = [] if generated_header else ['--host-prototypes']
    for index, (source, names, trusted) in enumerate(groups):
        if index:
            arguments.append('--from')
        arguments.append(source)
        arguments.extend(export_arguments(names, procedures or {}, value_roots))
        arguments.extend(_module_flags(source, trusted, asm_modules, c_hosts))

    checked = directory / "checked.h"
    interface = None
    if incremental:
        interface = export_local(native, arguments, checked)
    else:
        with checked.open('wb') as output:
            subprocess.run([native, 'export-local', *arguments], stdout=output, check=True)
    publish_if_changed(directory / 'local.h', Path(__file__).with_suffix('.h').read_bytes())
    prefix = '' if generated_header else f'#define VIVE_FFMPEG_HOST_HEADER "../{header}"\n'
    prefix += f'#define {include_macro} "{directory.name}/local.h"\n'
    publish_if_changed(adapter, prefix.encode() + (template or adapter).read_bytes())
    return checked, interface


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
    c_hosts: dict[Path, Path] = field(default_factory=dict)
    generated_header: bool = False

    def _options(self):
        return dict(procedures=self.procedures, value_roots=self.value_roots, asm_modules=self.asm_modules)

    def installed_locally(self, directory):
        # embed_exports binds the adapter to its private workers with this macro.
        adapter = directory / self.adapter
        return adapter.is_file() and f'#define {self.macro} "' in adapter.read_text()

    def embed(self, out, native, runtime, *, incremental=True):
        return embed_exports(out / self.adapter, native, runtime, self.macro, self.header, self.groups,
                             template=self.directory / self.adapter, c_hosts=self.c_hosts,
                             generated_header=self.generated_header, incremental=incremental, **self._options())

    def build(self, out, core, native, cc, local_exports=True, *, flags=(), incremental=False):
        out.mkdir(parents=True, exist_ok=True)
        headers = self.host_headers if self.generated_header else (self.header, *self.host_headers)
        for name in headers:
            publish_if_changed(out / name, (self.directory / name).read_bytes())

        # A bound C view uses member declarations from the configured caller.
        # Configure can still link the independent groups from the archive.
        independent = tuple(group for group in self.groups if group[0] not in self.c_hosts)
        options = self._options()
        if self.generated_header:
            options['generated_header'] = True
        if incremental:
            options['incremental'] = True
        archive = archive_exports(out, native, core / 'runtime', cc, self.header, self.archive,
                                  independent, flags, **options)
        if local_exports or self.c_hosts:
            self.embed(out, native, core / 'runtime', incremental=incremental or self.generated_header)
        else:
            publish_if_changed(out / self.adapter, (self.directory / self.adapter).read_bytes())
        return archive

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
