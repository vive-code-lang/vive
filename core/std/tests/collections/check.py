"""Compare collection traces on the checked machine and in native code."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
sys.path.insert(0, str(CORE.parent))
from core.tools.observations import first_difference

BACKEND = CORE / '.lake/build/bin/nativeC'
RUNTIME = CORE / 'runtime'
CC = (os.environ.get('CC', 'clang'), '-std=c11', '-O2', '-pthread', '-DVIVE_OBSERVE=1', '-I', RUNTIME)
MAX = (1 << 64) - 1
FAMILIES = {
    'vec': ('vector', 'Vector'),
    'seq': ('sequence', 'Deque'),
    'map': ('hash_map', 'Map'),
    'set': ('hash_set', 'Set'),
}
DENY_SEQUENCE_GROWTH = ('--deny', '0', '1')
DENY_TABLE_GROWTH = ('--deny', '17', '0')


def run(*args):
    proc = subprocess.run(args, cwd=CORE, text=True, capture_output=True)
    if proc.returncode:
        raise RuntimeError(f'{args}: {proc.stderr or proc.stdout}')
    return proc.stdout


class Trace:
    """Make each operation check its return edge and (when applicable) its value."""
    def __init__(self, root, family, capacity=None):
        library, brand = FAMILIES[family]
        self.drop = family + '_drop'
        self.body = [
            f'import {os.path.relpath(CORE / "std" / (library + ".vive"), root)}',
            f'proc main in %{brand}.empty ok - err -',
        ]
        if capacity is None:
            self.body.append(f'  call {family}_init else init_failed')
        else:
            slot = 'index' if family in ('seq', 'vec') else 'key'
            self.body += [f'  set {slot} {capacity}', f'  call {family}_with_capacity else init_failed']
        self.steps = 0

    def call(self, op, *, expect=True, result=None, **args):
        self.steps += 1
        label = f'op_{self.steps}'
        for slot, word in args.items():
            self.body.append(f'  set {slot} {word}')
        if expect:
            self.body.append(f'  call {op} else bad')
            if result is not None:
                self.body.append(f'  eq value {result} -> {label} bad')
                self.body.append(label + ':')
        else:
            self.body += [f'  call {op} -> bad {label}', label + ':']

    def source(self):
        return '\n'.join(self.body + [
            f'  call {self.drop} else drop_failed', '  return ok', 'drop_failed:', '  return err',
            'bad:', '  cleanup', '  return err', 'init_failed:', '  cleanup', '  return err', 'end', '',
        ])


def build(root, name, source):
    exe = root / name
    path = exe.with_suffix('.vive')
    path.write_text(source)
    c = exe.with_suffix('.c')
    c.write_text(run(BACKEND, '--observe', path))
    run(*CC, c, root / 'runtime.o', '-o', exe)
    return exe


def observe(exe, flags=(), status='ok'):
    case = ' '.join((exe.name, *flags))
    machine = json.loads(run(BACKEND, 'reference', exe.with_suffix('.vive'), '--observe', *flags))
    native = json.loads(run(exe, *flags))
    diff = first_difference(machine, native)
    assert not diff, f'{case}: {diff}'
    assert native['status'] == status, (case, native)
    for row in native['rows']:
        assert row['receipts'] == list(reversed(range(row['next']))), (case, row)
        assert not row['saved'], (case, row)
    return sum(row['next'] for row in native['rows'])


def check(root, name, source, flags=(), status='ok'):
    return observe(build(root, name, source), flags, status)


def growth(root, name, success, refusal, denial):
    exe = build(root, name, success)
    births = observe(exe)
    assert observe(exe, ('--allocation-fails',), 'err') == 0
    assert check(root, name + '-refusal', refusal, denial) == 1
    return births


def replay(checks):
    with tempfile.TemporaryDirectory(prefix='vive-collections-') as tmp:
        root = Path(tmp).resolve()
        run(*CC, '-c', RUNTIME / 'runtime.c', '-o', root / 'runtime.o')
        checks(root)


if __name__ == '__main__':
    sys.exit(subprocess.call([sys.executable, CORE / 'tests/run.py', 'stdlib-collections']))
