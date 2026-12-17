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


def observe(vive, cc, runtime, path):
    """Check pointer identity at free and output preservation on native refusal."""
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
        want = dict(ok=int(expected is not None), out=123456789 if expected is None else expected,
                    attempts=1, releases=0 if denied else 1, live=0)
        if data != want:
            raise ValueError(f'owner {inputs} deny={denied}: expected {want}, got {data}')
        return dict(inputs=inputs, deny=denied, **data)

    rows = [probe(inputs, expected) for inputs, expected in OWNER]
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
            report[name]['native_allocator'] = observe(vive, cc, runtime, path)
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--vive', default='vive')
    parser.add_argument('--runtime', type=Path, required=True, help='matching Vive SDK runtime headers')
    args = parser.parse_args()
    with TemporaryDirectory() as directory:
        print(json.dumps(run(args.vive, args.runtime, Path(directory)), indent=2))
