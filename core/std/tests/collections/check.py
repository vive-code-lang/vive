"""Compare collection traces on the checked machine and in native code."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from core.tests.integration.program_cases import CORE, TOOLS, Programs

BACKEND = TOOLS / 'nativeC'
MAX = (1 << 64) - 1
FAMILIES = {
    'vec': ('sequence', 'Vector'),
    'seq': ('sequence', 'Deque'),
    'map': ('hash_map', 'Map'),
    'set': ('hash_map', 'Set'),
}
DENY_SEQUENCE_GROWTH = ('--deny', '0', '1')
DENY_TABLE_GROWTH = ('--deny', '17', '0')


class Trace:
    """Make each operation check its return edge and (when applicable) its value."""
    def __init__(self, root, family, capacity=None):
        library, brand = FAMILIES[family]
        self.drop = family + '_drop'
        self.body = [
            f'import "{os.path.relpath(CORE / "std" / (library + ".vive"), root)}" as c',
            f'pub proc main in %c.{brand}.empty ok - err -',
        ]
        if capacity is None:
            self.body.append(f'  call c.{family}_init else init_failed')
        else:
            slot = 'index' if family in ('seq', 'vec') else 'key'
            self.body += [f'  set {slot} {capacity}', f'  call c.{family}_with_capacity else init_failed']
        self.steps = 0

    def call(self, op, *, expect=True, result=None, **args):
        self.steps += 1
        label = f'op_{self.steps}'
        for slot, word in args.items():
            self.body.append(f'  set {slot} {word}')
        if expect:
            self.body.append(f'  call c.{op} else bad')
            if result is not None:
                self.body.append(f'  eq value {result} -> {label} bad')
                self.body.append(label + ':')
        else:
            self.body += [f'  call c.{op} -> bad {label}', label + ':']

    def source(self):
        return '\n'.join(self.body + [
            f'  call c.{self.drop} else drop_failed', '  return ok', 'drop_failed:', '  return err',
            'bad:', '  cleanup', '  return err', 'init_failed:', '  cleanup', '  return err', 'end', '',
        ])


def build(programs, name, source):
    path = programs.work / (name + '.vive')
    path.write_text(source)
    return programs.build(path)


def observe(program, flags=(), status='ok'):
    case = ' '.join((program.executable.name, *flags))
    native = program.compare(flags)
    assert native['status'] == status, (case, native)
    for row in native['rows']:
        assert row['receipts'] == list(reversed(range(row['next']))), (case, row)
        assert not row['saved'], (case, row)
    return sum(row['next'] for row in native['rows'])


def check(programs, name, source, flags=(), status='ok'):
    return observe(build(programs, name, source), flags, status)


def growth(programs, name, success, refusal, denial):
    program = build(programs, name, success)
    births = observe(program)
    assert observe(program, ('--allocation-fails',), 'err') == 0
    assert check(programs, name + '-refusal', refusal, denial) == 1
    return births


def replay(checks):
    with tempfile.TemporaryDirectory(prefix='vive-collections-') as tmp:
        checks(Programs(Path(tmp).resolve(), os.environ.get('CC', 'clang'), (BACKEND, 'reference')))


if __name__ == '__main__':
    sys.exit(subprocess.call([sys.executable, CORE / 'tests/run.py', 'stdlib-collections']))
