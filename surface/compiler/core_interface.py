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
from copy import deepcopy

CORE = Path(__file__).resolve().parents[2] / 'core'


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


def select_declarations(interface, names):
    """Select checked metadata without widening visibility or granting admission.

    Preserve provider order, all fields and transitive nominal dependencies.
    Call only after a fresh successful query; this is not a cache or checker.
    """
    if isinstance(names, str):
        raise ValueError('select a sequence of distinct declaration names')
    names = tuple(names)
    if not names or any(not isinstance(name, str) or not name for name in names):
        raise ValueError('select nonempty declaration names')
    wanted = set(names)
    if len(wanted) != len(names):
        raise ValueError('select distinct declaration names')

    def index(rows):
        result = {}
        for row in rows:
            name = row.get('name')
            if not isinstance(name, str) or not name or name in result:
                raise ValueError('ambiguous or malformed checked declaration')
            result[name] = row
        return result

    procedures = index(interface['procedures'])
    nominals = index(interface['nominals'])
    for name in names:
        if name not in procedures:
            raise ValueError('declaration not visible in checked query: '+name)

    def references(value):
        pending = [value]
        while pending:
            item = pending.pop()
            if isinstance(item, dict):
                if item.get('kind') == 'nominal':
                    name = item.get('name')
                    if not isinstance(name, str) or not name:
                        raise ValueError('malformed nominal dependency')
                    yield name
                pending.extend(item.values())
            elif isinstance(item, list):
                pending.extend(item)

    selected = [p for p in interface['procedures'] if p['name'] in wanted]
    # Unknown envelope facts survive too; retain any nominal dependencies they
    # carry, without interpreting their meaning or inspecting private fields.
    envelope = {key: value for key, value in interface.items() if key not in ('procedures', 'nominals')}
    pending = set(references([selected, envelope])); used = set()
    while pending:
        name = pending.pop()
        if name not in nominals:
            raise ValueError('missing nominal declaration: '+name)
        used.add(name)
        pending.update(set(references(nominals[name])) - used)
    result = deepcopy(envelope)
    result['procedures'] = deepcopy(selected)
    result['nominals'] = deepcopy([n for n in interface['nominals'] if n['name'] in used])
    return result


def _run_query(source, *, within=False, lake=None, engine='interpreted', script=None,
               dependency='Vive.Values.Declarations', projection='interface'):
    """Refresh and serialize one query; callers validate their own reply schema."""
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
    env = {**os.environ, 'PATH': str(executable.parent) + os.pathsep + os.environ.get('PATH', '')}
    # `lake env lean --run` does not rebuild imported oleans. After a Core
    # structure changes, a stale declaration projection can misread its fields.
    # Let Lake refresh this exact query dependency before publishing any facts.
    stages = [(False, 'dependency build failed', [executable, 'build', dependency], 600),
              (True, 'rejected the program', arguments, 120)]
    # Lake writes shared dependency artifacts. Cooperating Surface processes
    # must not rebuild them concurrently or read midway through another refresh.
    # Direct Lake invocations still require ordinary checkout coordination.
    cache = CORE / '.lake'
    cache.mkdir(exist_ok=True)
    with (cache / 'surface-query.lock').open('a') as lock:
        fcntl.flock(lock.fileno(), fcntl.LOCK_EX)
        for is_query, failure, command, timeout in stages:
            result = subprocess.run([str(arg) for arg in command], cwd=CORE, env=env,
                                    capture_output=True, text=True, timeout=timeout)
            if result.returncode:
                diagnostic = '\n'.join(f'{name}:\n{text[-3000:]}' for name, text in
                                       (('stdout', result.stdout.strip()), ('stderr', result.stderr.strip())) if text)
                diagnostic = diagnostic or f'process exited with status {result.returncode}'
                if is_query and result.returncode == 65:
                    raise CoreSourceRejected(source, diagnostic)
                raise RuntimeError(f'Core declaration query {failure}:\n{diagnostic}')
    try:
        return json.loads(result.stdout)
    except (ValueError, RecursionError) as error:
        raise RuntimeError('Core declaration query returned malformed JSON') from error


def _validate_interface(interface):
    if not isinstance(interface, dict) or any(
        not isinstance(interface.get(key), list) or any(
            not isinstance(item, dict) or not isinstance(item.get('name'), str)
            for item in interface[key]) for key in ('procedures', 'nominals')):
        raise RuntimeError('Core declaration query returned an unsupported envelope')
    # Preserve every field, nested type and list order. Core owns their meaning.
    return interface


def query(source, *, within=False, lake=None, engine='interpreted'):
    return _validate_interface(_run_query(source, within=within, lake=lake, engine=engine))
