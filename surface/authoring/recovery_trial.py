# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Compare two text-only recovery bindings with their executable match try controls."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from textwrap import indent

import tiktoken

from native_budget import BudgetExceeded, check_budget
from syntax_trial import RECOVER


HERE = Path(__file__).resolve().with_name('recovery')
MAX = 2**64 - 1
# Independent expected words. None means outer refusal, not a handled claim error.
SCALAR = [((2,), 3), ((0,), 7), ((MAX - 1,), MAX), ((MAX,), None)]
OWNER = [((2, 1), 3), ((2, 0), 9), ((0, MAX), 1), ((0, 0), 7),
         ((MAX - 1, 1), MAX), ((MAX, 1), None),
         ((MAX - 7, 0), MAX), ((MAX - 6, 0), None)]


def lower(text):
    """Expand only the fixtures' terminal binding, not arbitrary Surface source."""
    prefix, binding, tail = text.partition(' := try ')
    before, _, name = prefix.rpartition('\n  ')
    match = re.fullmatch(r'([^\n]+)\n    else(\([^)]+\) =>[^\n]*\n(?:      [^\n]+\n)*)'
                         r'((?:  [^\n]+\n)+)', tail)
    if not binding or not name.isidentifier() or not match:
        raise ValueError('expected one terminal binding and refusal arm')
    call, refusal, success = match.groups()
    body = ' ' + success[2:] if success.count('\n') == 1 else '\n' + indent(success, '    ')
    return f'{before}\n  match try {call}\n    err{refusal}    ok({name}) =>{body}'


def check_tight_limits(case, data):
    """Exercise each ceiling separately on a real one-word initialization."""
    for metric, limit in (('attempts', 0), ('requested_bytes', 7), ('copy_bytes', 7)):
        try:
            check_budget(case, data, {metric: limit})
        except BudgetExceeded:
            continue
        raise ValueError(f'{case}: expected {metric} to exceed test ceiling {limit}, got {data[metric]}')


def observe(vive, cc, runtime, path):
    """Check one native call per process, including initialization and cleanup."""
    work = path.parent
    with (work / 'owner.c').open('wb') as unit:
        subprocess.run([vive, 'export', path, 'main', 'vive_trial_owner'], stdout=unit, check=True)
    observer = work / 'observer'
    subprocess.run([cc, '-std=c11', '-O2', '-I', work, '-I', runtime, HERE / 'observer.c',
                    '-o', observer], check=True)

    def probe(inputs, expected, denied=False):
        n, gate = inputs
        data = json.loads(subprocess.check_output(
            [observer], text=True, input=f'{n} {gate} {int(denied)}\n'))
        case = f'owner {inputs} deny={denied}'
        # One owner.from(n), even on arithmetic refusal. Denial still requests
        # storage, but must not copy the initializer or release a live owner.
        limits = dict(attempts=1, requested_bytes=8, copy_bytes=0 if denied else 8)
        check_budget(case, data, limits)
        want = dict(ok=int(expected is not None), out=123456789 if expected is None else expected,
                    attempts=1, requested_bytes=8, releases=0 if denied else 1, live=0)
        if any(data.get(key) != value for key, value in want.items()):
            raise ValueError(f'{case}: expected {want}, got {data}')
        return dict(inputs=inputs, deny=denied, ceilings=limits, **data)

    rows = [probe(inputs, expected) for inputs, expected in OWNER]
    check_tight_limits(f'owner {rows[0]["inputs"]} deny=False', rows[0])
    rows.append(probe((2, 1), None, denied=True))
    return rows


def run(vive, runtime, work):
    cc = os.environ.get('CC', 'cc')
    report = dict(version=subprocess.check_output([vive, '--version'], text=True).strip(),
                  cc=subprocess.check_output([cc, '--version'], text=True).splitlines()[0],
                  tiktoken=tiktoken.__version__, executed='match try controls only')
    encoders = [tiktoken.get_encoding(key) for key in ('cl100k_base', 'o200k_base')]
    for name, control, cases in [('scalar', RECOVER, SCALAR),
                                 ('owner', (HERE / 'owner.vive').read_text(), OWNER)]:
        candidate = (HERE / f'{name}.txt').read_text()
        if lower(candidate) != control:
            raise ValueError(f'{name}: expansion differs from independent control')
        path = work / f'{name}.vive'
        path.write_text(control)
        subprocess.run([vive, 'check', path], stdout=subprocess.PIPE, check=True)
        tokens = {enc.name: dict(control=len(enc.encode_ordinary(control)),
                                 candidate=len(enc.encode_ordinary(candidate))) for enc in encoders}
        rows = []
        for inputs, expected in cases:
            result = json.loads(subprocess.check_output(
                [vive, 'opt', 'probe', path, 'main', '--', *map(str, inputs)]))
            want = dict(status='err' if expected is None else 'ok', result=expected)
            if result['match'] is not True or result['reference'] != want or result['native'] != want:
                raise ValueError(f'{name} {inputs}: expected {want}, got {result}')
            rows.append(dict(inputs=inputs, expected=want, reference=result['reference'], native=result['native']))

        # Size the SDK's fixed-input executable, not the instrumented observer.
        inputs, expected = cases[0]
        binary = work / name
        subprocess.run([vive, 'build', path, '--entry', 'main', '--inputs', *map(str, inputs),
                        '-o', binary], stdout=subprocess.PIPE, check=True)
        data = json.loads(subprocess.check_output([binary]))
        if data['status'] != 'ok' or data['rows'][0]['word'] != expected:
            raise ValueError(f'{name} {inputs}: unexpected binary observation {data}')
        report[name] = dict(expansion_matches_control=True, tokens=tokens, probes=rows,
                            fixed_inputs=inputs, executable_bytes=binary.stat().st_size, observation=data)
        if name == 'owner':
            report[name]['native_budget_scope'] = dict(
                boundary='one exported main call including owner initialization and cleanup',
                attempts='VV_MALLOC calls', requested_bytes='VV_MALLOC bytes including denied requests',
                copy_bytes='explicit memcpy and memmove bytes in the export and included headers; '
                           'excludes scalar stores, compiler-generated copies and library internals')
            report[name]['native_allocator'] = observe(vive, cc, runtime, path)
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--vive', default='vive')
    parser.add_argument('--runtime', type=Path, required=True, help='matching Vive SDK runtime headers')
    args = parser.parse_args()
    with TemporaryDirectory() as directory:
        print(json.dumps(run(args.vive, args.runtime, Path(directory)), indent=2))
