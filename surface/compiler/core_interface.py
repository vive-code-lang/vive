"""Read Core's checked declaration projection without rebuilding its analysis.

This is query-only tooling. The result grants no execution authority and does
not establish resource disposability, a cleanup policy or source immutability.
"""
import fcntl
import json
import os
from pathlib import Path
import shutil
import subprocess

CORE = Path(__file__).resolve().parents[2] / 'core'


def query(source, *, within=False, lake=None, engine='interpreted'):
    if engine not in ('interpreted', 'compiled'):
        raise ValueError('Core declaration engine must be interpreted or compiled')
    source = Path(source).resolve(strict=True)
    executable = lake or os.environ.get('LAKE') or shutil.which('lake')
    resolved = shutil.which(str(executable)) if executable else None
    if not resolved:
        raise RuntimeError('Core declaration query requires pinned Lake; use --lake or LAKE')
    # Keep a Lake shim's basename: resolving an elan symlink invokes elan itself.
    executable = Path(resolved).absolute()
    script = CORE / 'tools/declarations.lean'
    if not script.is_file():
        raise RuntimeError('Core checked declaration query is unavailable in this checkout')
    arguments = [executable, 'env', 'lean', '--run', script]
    if within:
        arguments += ['--', '--within']
    arguments.append(source)
    dependency = 'Vive.Values.Declarations'
    if engine == 'compiled':
        dependency = 'declarations'
        arguments = [CORE / '.lake/build/bin/declarations']
        if within:
            arguments.append('--within')
        arguments.append(source)
    env = {**os.environ, 'PATH': str(executable.parent) + os.pathsep + os.environ.get('PATH', '')}
    # `lake env lean --run` does not rebuild imported oleans. After a Core
    # structure changes, a stale declaration projection can misread its fields.
    # Let Lake refresh this exact query dependency before publishing any facts.
    stages = [('dependency build failed', [executable, 'build', dependency], 600),
              ('rejected the program', arguments, 120)]
    # Lake writes shared dependency artifacts. Cooperating Surface processes
    # must not rebuild them concurrently or read midway through another refresh.
    # Direct Lake invocations still require ordinary checkout coordination.
    cache = CORE / '.lake'
    cache.mkdir(exist_ok=True)
    with (cache / 'surface-query.lock').open('a') as lock:
        fcntl.flock(lock.fileno(), fcntl.LOCK_EX)
        for failure, command, timeout in stages:
            result = subprocess.run([str(arg) for arg in command], cwd=CORE, env=env,
                                    capture_output=True, text=True, timeout=timeout)
            if result.returncode:
                diagnostic = '\n'.join(f'{name}:\n{text[-3000:]}' for name, text in
                                       (('stdout', result.stdout.strip()), ('stderr', result.stderr.strip())) if text)
                diagnostic = diagnostic or f'process exited with status {result.returncode}'
                raise RuntimeError(f'Core declaration query {failure}:\n{diagnostic}')
    try:
        interface = json.loads(result.stdout)
    except (ValueError, RecursionError) as error:
        raise RuntimeError('Core declaration query returned malformed JSON') from error
    if not isinstance(interface, dict) or any(
        not isinstance(interface.get(key), list) or any(
            not isinstance(item, dict) or not isinstance(item.get('name'), str)
            for item in interface[key]) for key in ('procedures', 'nominals')):
        raise RuntimeError('Core declaration query returned an unsupported envelope')
    # Preserve every field, nested type and list order. Core owns their meaning.
    return interface
