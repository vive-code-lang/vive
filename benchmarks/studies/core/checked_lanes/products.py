"""Prepare issued units and link the measured native actors in a shared cache."""
from dataclasses import dataclass
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from benchmarks.toolchain_sources import issuer_lock
from . import issuers

HERE = Path(__file__).resolve().parent


def command(argv, **kwargs):
    return subprocess.check_output(list(map(str, argv)), text=True, **kwargs)


@dataclass
class Products:
    repo: Path
    cache: Path
    overrides: dict
    rust_compiler: str | None
    lake: str
    ffmpeg_source: Path | None = None
    ffmpeg_build: Path | None = None

    @property
    def rustc(self):
        if self.rust_compiler is None:
            self.rust_compiler = command(['rustup', 'which', '--toolchain', '1.88.0', 'rustc']).strip()
        return self.rust_compiler

    def core(self, role):
        if role not in self.overrides:
            self.overrides[role] = issuers.prepare(self.repo, self.cache / 'issuers', role, lake=self.lake)
        return self.overrides[role]

    def artifact(self, name, build):
        target = self.cache / 'products' / name
        with issuer_lock(target):
            if not target.exists():
                target.parent.mkdir(parents=True, exist_ok=True)
                with TemporaryDirectory(dir=target.parent) as work:
                    temporary = Path(work) / target.name
                    build(temporary)
                    temporary.replace(target)
        return target

    def export(self, role, source, root, symbol):
        core = self.core(role)
        if role == 'after':
            for original in source.parent.glob('*.vive'):
                adapted = self.artifact(
                    f'inputs/{role}/{source.parent.name}/{original.name}',
                    lambda path, original=original: path.write_text(original.read_text().replace('import storage\n', ''))
                )
                if original.name == source.name:
                    selected = adapted
            source = selected
        def emit(target):
            target.write_text(command([core / '.lake/build/bin/nativeC','export',source,root,symbol],cwd=core))
        return self.artifact(f'issued/{role}/{source.stem}/{symbol}.c',emit)


@dataclass
class Invocation:
    argv: list
    units: int
    boundary: str
    source_role: str


def cc(family):
    return 'clang-18' if family == 'clang' else 'gcc-13'


def cxx(family):
    return 'clang++-18' if family == 'clang' else 'g++-13'


def runtime_flags(family,runtime,compiler_rt):
    if family=='gcc': return []
    flags=['--rtlib='+runtime]
    if runtime=='compiler-rt' and compiler_rt:
        directory=command([cc(family),'--print-resource-dir']).strip()
        flags.extend(['-resource-dir',compiler_rt,'-isystem',str(Path(directory)/'include')])
    return flags
