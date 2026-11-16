"""Read Core's checked declaration projection without rebuilding its analysis.

This is query-only tooling. The result grants no execution authority and does
not establish resource disposability, a cleanup policy or source immutability.
"""
from contextlib import contextmanager
from dataclasses import dataclass
import fcntl
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from .core_declarations import select_declarations, validate_interface

CORE = Path(__file__).resolve().parents[2] / 'core'


@dataclass(frozen=True)
class ProviderSource:
    """A source identity paired with the checked Core declaration projection."""
    entry: Path
    interface: dict


class CoreSourceRejected(RuntimeError):
    """Core's declaration process explicitly rejected loaded source (exit 65).

    The dependency path is known; a Surface span is not. Keep the bounded Core
    diagnostic without guessing line numbers from its text.
    """
    def __init__(self, source, detail):
        self.source, self.detail = str(source), detail
        super().__init__(f'Core rejected dependency {self.source}:\n{detail}')

    def record(self):
        return dict(code='S_CORE_REJECTED', source=self.source,
                    phase='core-declarations', message=self.detail)


@contextmanager
def query_batch():
    """Keep the declarations toolchain stable while issuing related projections."""
    cache = CORE / '.lake'
    cache.mkdir(exist_ok=True)
    with (cache / 'surface-query.lock').open('a') as lock:
        fcntl.flock(lock.fileno(), fcntl.LOCK_EX)
        yield _Queries()


def _run(command, env, *, failure, timeout, source=None):
    result = subprocess.run([str(arg) for arg in command], cwd=CORE, env=env,
                            capture_output=True, text=True, timeout=timeout)
    if result.returncode:
        diagnostic = '\n'.join(f'{name}:\n{text[-3000:]}' for name, text in
                               (('stdout', result.stdout.strip()), ('stderr', result.stderr.strip())) if text)
        diagnostic = diagnostic or f'process exited with status {result.returncode}'
        if source is not None and result.returncode == 65:
            raise CoreSourceRejected(source, diagnostic)
        raise RuntimeError(f'Core declaration query {failure}:\n{diagnostic}')
    return result.stdout


class _Queries:
    def __init__(self):
        self.prepared = set()

    def read(self, executable, dependency, arguments, source):
        env = {**os.environ, 'PATH': str(executable.parent) + os.pathsep + os.environ.get('PATH', '')}
        if sys.platform == 'darwin':
            env.setdefault('MACOSX_DEPLOYMENT_TARGET', '14.0')
        key = executable, dependency
        if key not in self.prepared:
            _run([executable, 'build', dependency], env, failure='dependency build failed', timeout=600)
            self.prepared.add(key)
        raw = _run(arguments, env, failure='rejected the program', timeout=120, source=source)
        try:
            return json.loads(raw)
        except (ValueError, RecursionError) as error:
            raise RuntimeError('Core declaration query returned malformed JSON') from error


def read_projection(source, *, within=False, lake=None, engine='interpreted', script=None,
                    dependency='Vive.Core.Declarations', projection='interface', batch=None):
    """Read fresh Core facts using the dependencies of this projection."""
    if engine not in ('interpreted', 'compiled'):
        raise ValueError('Core declaration engine must be interpreted or compiled')
    if projection not in ('interface', 'snapshot', 'sources'):
        raise ValueError('Core query projection must be interface, snapshot or sources')
    if projection != 'interface' and (within or script is not None):
        raise ValueError('source projections require the public Core query route')
    source = Path(source).resolve(strict=True)
    executable = lake or os.environ.get('LAKE') or shutil.which('lake')
    resolved = shutil.which(str(executable)) if executable else None
    if not resolved:
        raise RuntimeError('Core declaration query requires pinned Lake; use --lake or LAKE')
    # Keep a Lake shim's basename: resolving an elan symlink invokes elan itself.
    executable = Path(resolved).absolute()
    if script is not None and (within or engine != 'interpreted'):
        raise ValueError('a source query script requires the ordinary interpreted route')
    script = Path(script) if script is not None else CORE / 'tools/declarations.lean'
    if not script.is_file():
        raise RuntimeError('Core checked declaration query is unavailable in this checkout')
    arguments = [executable, 'env', 'lean', '--run', script]
    flag = '--within' if within else '--'+projection if projection != 'interface' else None
    if flag:
        arguments += ['--', flag]
    arguments.append(source)
    if engine == 'compiled':
        dependency = 'declarations'
        arguments = [CORE / '.lake/build/bin/declarations']
        if flag:
            arguments.append(flag)
        arguments.append(source)
    if batch is not None:
        return batch.read(executable, dependency, arguments, source)
    with query_batch() as queries:
        return queries.read(executable, dependency, arguments, source)


def query(source, *, within=False, lake=None, engine='interpreted'):
    return validate_interface(read_projection(source, within=within, lake=lake, engine=engine))
