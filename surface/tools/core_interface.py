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

from .core_declarations import validate_interface
from .native_driver import CORE, INSTALLED, ROOT
from .native_frontend import request


@dataclass(frozen=True)
class ProviderSource:
    """Provider roots with an optional externally checked declaration projection."""
    entry: Path | str
    interface: dict | None = None
    additional: tuple[Path | str, ...] = ()

    @property
    def roots(self):
        return (self.entry, *self.additional)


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
def query_batch(*, engine='interpreted'):
    """Share external tool preparation. The frontend owns its request stream."""
    if engine == 'surface':
        yield None
        return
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
        env['VIVE_LIBRARY_ROOT'] = str(Path(env.get('VIVE_LIBRARY_ROOT', ROOT)).resolve())
        raw = _run(arguments, env, failure='rejected the program', timeout=120, source=source)
        try:
            return json.loads(raw)
        except (ValueError, RecursionError) as error:
            raise RuntimeError('Core declaration query returned malformed JSON') from error


def provider_engine(engine, lake):
    """Use the running frontend unless the caller selected a separate Lake query."""
    if INSTALLED:
        if engine or lake:
            raise ValueError('--core-query and --lake require a source checkout')
        return 'surface'
    return engine or ('interpreted' if lake or os.environ.get('LAKE') else 'surface')


def read_projection(source, *additional, within=False, lake=None, engine='interpreted',
                    projection='interface', batch=None):
    """Read current Core facts in the frontend or refresh the selected external tool."""
    if engine not in ('surface', 'interpreted', 'compiled'):
        raise ValueError(f'unknown Core declaration engine {engine!r}')
    if projection not in ('interface', 'snapshot', 'sources'):
        raise ValueError('Core query projection must be interface, snapshot or sources')
    if projection != 'interface' and within:
        raise ValueError('--within requires the interface projection')
    source = Path(source).resolve(strict=True)
    roots = [Path(root).resolve(strict=True) for root in additional]
    if engine == 'surface':
        return request('provider-' + projection, path=source, additionalRoots=roots, within=within)
    executable = lake or os.environ.get('LAKE') or shutil.which('lake')
    resolved = shutil.which(str(executable)) if executable else None
    if not resolved:
        raise RuntimeError('Core declaration query requires pinned Lake; use --lake or LAKE')
    # Keep a Lake shim's basename: resolving an elan symlink invokes elan itself.
    executable = Path(resolved).absolute()
    if engine == 'compiled':
        dependency = 'declarations'
        arguments = [CORE / '.lake/build/bin/declarations']
    else:
        dependency = 'Vive.Core.Declarations'
        arguments = [executable, 'env', 'lean', '--run', CORE / 'tools/declarations.lean', '--']
    if within:
        arguments.append('--within')
    elif projection != 'interface':
        arguments.append('--' + projection)
    arguments.append(source)
    arguments.extend(roots)
    if batch is not None:
        return batch.read(executable, dependency, arguments, source)
    with query_batch() as queries:
        return queries.read(executable, dependency, arguments, source)


def query(source, *additional, within=False, lake=None, engine='interpreted'):
    raw = read_projection(source, *additional, within=within, lake=lake, engine=engine,
                          projection='snapshot' if additional else 'interface')
    return validate_interface(raw['interface'] if additional else raw)
