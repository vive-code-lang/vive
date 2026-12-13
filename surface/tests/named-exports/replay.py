#!/usr/bin/env python3
"""Compose renamed modules and replay the independent two-output histories."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CORE = ROOT / 'core'
sys.path.insert(0, str(ROOT))
from surface.tests.propagation.transport import caller

HELPERS = json.loads((HERE / 'cases.json').read_text())
APPLICATION = json.loads((HERE / 'application-cases.json').read_text())
PROFILES = (['-O0'], ['-O2'], ['-O1', '-g', '-fsanitize=address,undefined',
                                 '-fno-sanitize-recover=all', '-fno-omit-frame-pointer'])


def run(*argv):
    return subprocess.check_output(argv, cwd=CORE, text=True)


def check(rows, cases):
    for line, case in zip(rows.splitlines(), cases, strict=True):
        expected = case['expected']
        wanted = dict(inputs=case['inputs'], ok=expected['status'] == 'returned',
                      words=expected['words'], fault=None)
        actual = json.loads(line)
        assert actual == wanted, (actual, wanted)


def replay(work, source, cases, lake, cc):
    path = work / source
    inputs = [','.join(map(str, case['inputs'])) for case in cases]
    check(run(lake, 'env', 'lean', '--run', HERE.parent / 'results/Reference.lean', path, 'pair', *inputs), cases)
    unit, adapter, binary = work / 'export.c', work / 'host.c', work / 'host'
    unit.write_text(run(CORE / '.lake/build/bin/nativeC', 'export', path, 'pair', 'vive_outcome'))
    adapter.write_text(caller(len(cases[0]['inputs']), 2))
    for flags in PROFILES:
        run(cc, '-std=c11', *flags, '-I', CORE / 'runtime', unit, adapter, '-o', binary)
        check(run(binary, *inputs), cases)
    print(f'{source} passed {len(cases)} Reference and {len(cases) * len(PROFILES)} native calls')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--cc', default='cc')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as scratch:
        work = Path(scratch)
        # Every product exports the same spelling. Each importer selects its
        # worker and nominal types from one file, including both Small domains.
        for entry, types in [('left', 'Small'), ('right', 'Small'), ('array_compatible', 'Kind'),
                             ('doc_stream_action', 'Event, Action')]:
            module = work / f'part_{entry}.vive'
            run(ROOT / 'vive', 'emit-core-export', HERE / f'{entry}.vive', '--entry', entry,
                '--export-name', 'apply', '--output', module)
            (work / f'{entry}.vive').write_text(f'pub import "{module.name}" (apply as {entry}, {types})\n')
        for source, cases in [('pair.vive', HELPERS['cases']), ('application.vive', APPLICATION['cases'])]:
            (work / source).write_bytes((HERE / source).read_bytes())
            replay(work, source, cases, args.lake, args.cc)

        control = HELPERS['wrong_result_control']
        wrong = {'inputs': [control['input']], 'expected': {'status': 'returned', 'words': control['wrong_words']}}
        assert wrong not in HELPERS['cases']
        (work / 'wrong.vive').write_text((work / 'pair.vive').read_text().replace('word(y)', 'word(y) + 1'))
        replay(work, 'wrong.vive', [wrong], args.lake, args.cc)


if __name__ == '__main__':
    main()
