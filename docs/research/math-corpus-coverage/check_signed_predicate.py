#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Qualify Surface signed `a > b` on real inline/shared checked exports."""
import itertools
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from check_wide_arithmetic import CORE, MAX, Case, build, command, export, word_call

SOURCE = CORE.parent / 'surface/tests/numeric/signed/predicate.vive'
PROJECTION = 'tests/integration/integers/SignedPredicate.lean'
MINIMUM = -(1 << 63)
MAXIMUM = (1 << 63) - 1
PAIRS = list(itertools.product(range(-3, 4), repeat=2)) + [
    (MINIMUM, MINIMUM), (MAXIMUM, MAXIMUM), (MINIMUM, MAXIMUM), (MAXIMUM, MINIMUM),
    (MINIMUM, 0), (0, MINIMUM), (MAXIMUM, -1), (-1, MAXIMUM),
    (MINIMUM, MINIMUM + 1), (MAXIMUM, MAXIMUM - 1),
]
RESULTS = {'value': (1, 0), 'branch': (17, 29)}


def signed_cases(kind):
    true, false = RESULTS[kind]
    return [(a, b, true if a > b else false) for a, b in PAIRS]


def wire(n):
    return n if abs(n) < (1 << 53) else str(n)


def surface(lean):
    requests = []
    expected = []
    for kind in RESULTS:
        for a, b, want in signed_cases(kind):
            requests.append(dict(operation='run', path=str(SOURCE), entry='compare_' + kind,
                                 inputs=[wire(a), wire(b)]))
            expected.append(dict(status='ok', value=bool(want) if kind == 'value' else want))
    responses = command(lean, '--run', '--', 'SurfaceMain.lean', 'serve',
                        stdin=''.join(json.dumps(row) + '\n' for row in requests))
    for request, want, row in zip(requests, expected, map(json.loads, responses.splitlines()), strict=True):
        result = row['result']['observation']
        assert type(result['value']) is type(want['value']) and result == want, (request, result, want)
    return len(requests)


def probe(lean, ir, entry, cases):
    """Read observations without deriving the expected decision from Core or Lean."""
    requests = [dict(entry=entry, inputs=row.inputs) for row in cases]
    raw = command(lean, '--run', '--', 'tests/integration/integers/WideBoundary.lean', ir,
                  stdin=json.dumps(requests) + '\n')
    rows = list(map(json.loads, raw.splitlines()))
    assert len(rows) == len(cases), (entry, len(rows), len(cases))
    for row in rows:
        assert type(row['ok']) is bool and type(row['words']) is list and all(
            type(word) is int for word in row['words']), (entry, row)
    return rows


def certify(lean, ir, entry, kind, mode, *, reject=False):
    result = subprocess.run([lean, '--run', '--', PROJECTION, ir, entry, kind, mode], cwd=CORE,
                            text=True, capture_output=True, timeout=30)
    reports = re.findall(r"(?m)^[^\n]*\b(certifiedProjection|referenceStep)'?[^\n]*?"
                         r"(does not depend on any axioms|depends on axioms: \[[^]]*\])", result.stdout)
    assert sorted(name for name, _ in reports) == ['certifiedProjection', 'referenceStep'], result.stdout
    reports = [(name, ' '.join(report.split())) for name, report in reports]
    for name, report in reports:
        if 'depends on axioms:' in report:
            reported = report.partition('depends on axioms: ')[2]
            axioms = set(reported[1:-1].split(', '))
            assert axioms <= {'propext', 'Quot.sound', 'Classical.choice'}, (name, report)
    lines = result.stdout.splitlines()
    if reject:
        assert result.returncode == 1 and result.stderr.startswith('signed predicate mismatch:'), (
            ir, result.returncode, result.stdout, result.stderr)
    else:
        assert result.returncode == 0 and lines[-1] == f'certified {entry} {mode}', (
            ir, result.returncode, result.stdout, result.stderr)
    return '\n'.join(f'{name} {report}' for name, report in sorted(reports))


def mutation(text, instruction, index):
    """Swap two adjacent operands on one generated instruction."""
    regex = rf'(?m)^(\s*(?:[^\s:]+:\s+)?{re.escape(instruction)}[ \t]+)([^\r\n]+)$'
    def change(match):
        fields = match[2].split()
        assert index + 1 < len(fields), match[0]
        fields[index], fields[index + 1] = fields[index + 1], fields[index]
        return match[1] + ' '.join(fields)
    mutated, count = re.subn(regex, change, text)
    assert count == 1 and mutated != text, (instruction, index, count)
    return mutated


def without_bias(text):
    pattern = r'(?m)^(\s*(?:[^\s:]+:\s+)?)xor([ \t]+\S+[ \t]+\S+)[ \t]+9223372036854775808[ \t]*$'
    mutated, count = re.subn(pattern, r'\1set\2', text)
    assert count == 2, count
    return mutated


def swap_branch_targets(text):
    # In this export, true falls through to the immediately following label.
    pattern = r'(?m)^([ \t]*lt \S+ \S+) else (\S+)\n([^\s:]+):$'
    mutated, count = re.subn(pattern, r'\1 -> \2 \3\n\3:', text)
    assert count == 1, count
    return mutated


def expected(case):
    return dict(ok=True, words=list(case.outputs), fault=None, destination=None)


def controls(lean, work, exports):
    swaps = [
        ('missing-bias', 'value', 'inline', without_bias, (0, -1), 0),
        ('swapped-operands', 'value', 'inline', lambda src: mutation(src, 'select.lt', 1), (2, -1), 0),
        ('swapped-select-arms', 'value', 'inline', lambda src: mutation(src, 'select.lt', 3), (2, -1), 0),
        ('swapped-actuals', 'value', 'shared', lambda src: mutation(src, 'call', 1), (2, -1), 0),
        ('swapped-destinations', 'branch', 'shared', swap_branch_targets, (0, 0), 17),
        ('swapped-branch-actuals', 'branch', 'shared', lambda src: mutation(src, 'call', 1), (2, -1), 29),
    ]
    for name, kind, mode, mutate, (a, b), bad in swaps:
        entry = 'compare_' + kind
        ir = work / (name + '.vive')
        ir.write_text(mutate(exports[kind, mode].read_text()))
        certify(lean, ir, entry, kind, mode, reject=True)
        want = RESULTS[kind][int(a <= b)]
        assert bad != want, name
        case = Case(entry, (a & MAX, b & MAX), (bad,))
        assert probe(lean, ir, entry, [case]) == [expected(case)], name
    return len(swaps)


def verify(lean, work):
    source_rows = surface(lean)
    reference_rows = native_rows = 0
    exports = {}
    axioms = set()
    for kind in RESULTS:
        entry = 'compare_' + kind
        cases = [Case(entry, (a & MAX, b & MAX), (want,)) for a, b, want in signed_cases(kind)]
        for mode in ('inline', 'shared'):
            directory = work / f'{kind}-{mode}'
            directory.mkdir()
            ir = directory / 'generated.vive'
            command(lean, '--run', '--', 'SurfaceMain.lean', 'emit-core-export', SOURCE,
                    '--entry', entry, '--export-name', entry, '--calls', mode, '--output', ir)
            exports[kind, mode] = ir
            axioms.add(certify(lean, ir, entry, kind, mode))
            for case, observed in zip(cases, probe(lean, ir, entry, cases), strict=True):
                assert observed == expected(case), (kind, mode, case, observed)
                reference_rows += 1
            native = export(lean, ir, entry, directory)
            for opt in ('-O0', '-O2'):
                image, _, _ = build(native, opt)
                word_call(getattr(image, 'vive_wide_' + entry), cases, 1)
                native_rows += len(cases)
    mutants = controls(lean, work, exports)
    print('\n'.join(sorted(axioms)))
    print(f'Signed predicate: {source_rows} Surface-driver, {reference_rows} checked Core Reference, '
          f'{native_rows} native; {len(exports)} certified shapes; {mutants} admitted and rejected mutants')


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit('usage: python3 -B check_signed_predicate.py LEAN (assertions enabled)')
    with tempfile.TemporaryDirectory(prefix='vive-signed-predicate-') as temporary:
        verify(Path(sys.argv[1]).resolve(), Path(temporary))
