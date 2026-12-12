#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Qualify Surface signed `a > b` on real inline/shared checked exports."""
from functools import partial
import itertools
import json
import os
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
RESULTS = {'value': (1, 0), 'branch': (17, 29), 'join': (17, 29)}
SHARED_WORKER_REFUSAL = 'shared signed worker does not preserve the retained formals and expected result'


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


def prepare_projection(lean, work):
    module = Path(PROJECTION)
    compiled = work / module.with_suffix('.olean')
    compiled.parent.mkdir(parents=True)
    report = subprocess.run([lean, '-o', compiled, PROJECTION], cwd=CORE, text=True,
                            capture_output=True, timeout=100)
    assert report.returncode == 0, (report.stdout, report.stderr)
    reports = re.findall(r"(?m)^[^\n]*\b(certifiedProjection|referenceStep|certifyInline|certifyShared)'?[^\n]*?"
                         r"(does not depend on any axioms|depends on axioms: \[[^]]*\])", report.stdout)
    names = sorted(name for name, _ in reports)
    assert names == ['certifiedProjection', 'certifyInline', 'certifyShared', 'referenceStep'], report.stdout
    reports = [(name, ' '.join(details.split())) for name, details in reports]
    for name, details in reports:
        if 'depends on axioms:' in details:
            reported = details.partition('depends on axioms: ')[2]
            axioms = set(reported[1:-1].split(', '))
            assert axioms <= {'propext', 'Quot.sound', 'Classical.choice'}, (name, details)
    wrapper = work / 'RunSignedPredicate.lean'
    wrapper.write_text('import ' + '.'.join(module.with_suffix('').parts) + '\n', encoding='utf-8')
    env = {**os.environ, 'LEAN_PATH': os.pathsep.join(filter(None, (str(work), os.getenv('LEAN_PATH'))))}
    return (partial(certify, lean, wrapper, env), partial(observe_slots, lean, wrapper, env),
            '\n'.join(f'{name} {details}' for name, details in sorted(reports)))


def certify(lean, wrapper, env, ir, entry, kind, mode, *, reject_prefix=None):
    result = subprocess.run([lean, '--run', '--', wrapper, ir, entry, kind, mode], cwd=CORE, env=env,
                            text=True, capture_output=True, timeout=30)
    lines = result.stdout.splitlines()
    full = 'certified complete inline Reference frame' in lines
    shared = 'certified complete shared Reference frame' in lines
    if reject_prefix is not None:
        assert result.returncode == 1 and not (full or shared) and result.stderr.startswith(reject_prefix), (
            ir, result.returncode, result.stdout, result.stderr)
    else:
        assert result.returncode == 0 and lines[-1] == f'certified {entry} {mode}', (
            ir, result.returncode, result.stdout, result.stderr)
        assert full == (mode == 'inline'), result.stdout
        assert shared == (mode == 'shared'), result.stdout
    return full, shared


def observe_slots(lean, wrapper, env, ir, entry, a, b):
    result = subprocess.run([lean, '--run', '--', wrapper, 'observe-shared-slots', ir, entry,
                             str(a & MAX), str(b & MAX)], cwd=CORE, env=env, text=True,
                            capture_output=True, timeout=30)
    assert result.returncode == 0, (result.stdout, result.stderr)
    return json.loads(result.stdout)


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
    # Generated true may fall through or be printed as an explicit first edge.
    fallthrough = r'(?m)^([ \t]*lt \S+ \S+) else (\S+)\n([^\s:]+):$'
    mutated, count = re.subn(fallthrough, r'\1 -> \2 \3\n\3:', text)
    if count == 0:
        explicit = r'(?m)^([ \t]*lt \S+ \S+ ->) (\S+) (\S+)$'
        mutated, count = re.subn(explicit, r'\1 \3 \2', text)
    assert count == 1 and text != mutated, text
    return mutated


def expected(case):
    return dict(ok=True, words=list(case.outputs), fault=None, destination=None)


def overwrite_restored_output(text):
    """Keep the actuals but replace the live result with an untouched caller input."""
    wrapper, end, worker = text.partition('\nend\n')
    assert end and wrapper.startswith('proc compare_value '), text
    wrapper, count = re.subn(r'(?m)^([ \t]*call [^\n]+\n)([ \t]*)return ok$',
                             r'\1\2set v0 v1\n\2return ok', wrapper)
    assert count == 1, text
    return wrapper + end + worker


def change_worker_exit(text, replacement, *, mutable_formal=None, output_operand='_s2'):
    wrapper, end, worker = text.partition('\nend\n')
    assert end and worker.startswith('private proc '), text
    if mutable_formal:
        # A val formal writes its private copy, not the passed physical slot.
        worker, count = re.subn(rf'(?m)^(private proc [^\n]*)\bval ({mutable_formal}:word\b)', r'\1\2', worker)
        assert count == 1, text
    worker, count = re.subn(rf'(?m)^([ \t]*)set v0 {re.escape(output_operand)}$', replacement, worker)
    assert count == 1, text
    return wrapper + end + worker


def controls(lean, certify_export, work, exports):
    swaps = [
        ('missing-bias', 'value', 'inline', without_bias, (0, -1), 0),
        ('swapped-operands', 'value', 'inline', lambda src: mutation(src, 'select.lt', 1), (2, -1), 0),
        ('swapped-select-arms', 'value', 'inline', lambda src: mutation(src, 'select.lt', 3), (2, -1), 0),
        ('swapped-inline-destinations', 'branch', 'inline', swap_branch_targets, (0, 0), 17),
        ('swapped-join-destinations', 'join', 'inline', swap_branch_targets, (0, 0), 17),
        ('swapped-actuals', 'value', 'shared', lambda src: mutation(src, 'call', 1), (2, -1), 0),
        ('overwrite-restored-output', 'value', 'shared', overwrite_restored_output, (1, 2), 1),
        ('wrong-worker-result', 'value', 'shared', lambda src: change_worker_exit(src, r'\1set v0 v2'), (0, 1), 1),
        ('swapped-destinations', 'branch', 'shared', swap_branch_targets, (0, 0), 17),
        ('swapped-branch-actuals', 'branch', 'shared', lambda src: mutation(src, 'call', 1), (2, -1), 29),
    ]
    for name, kind, mode, mutate, (a, b), bad in swaps:
        entry = 'compare_' + kind
        ir = work / (name + '.vive')
        ir.write_text(mutate(exports[kind, mode].read_text()))
        prefix = 'signed predicate mismatch:' + (' inline Reference projection' if mode == 'inline' else '')
        if name in ('swapped-actuals', 'swapped-branch-actuals'):
            prefix = 'shared frame requires ordered copied inputs'
        elif name == 'overwrite-restored-output':
            prefix = 'shared wrapper must return directly from the restored output'
        elif name == 'wrong-worker-result':
            prefix = SHARED_WORKER_REFUSAL
        elif name == 'swapped-destinations':
            prefix = SHARED_WORKER_REFUSAL + ': wrong result'
        certify_export(ir, entry, kind, mode, reject_prefix=prefix)
        want = RESULTS[kind][int(a <= b)]
        assert bad != want, name
        case = Case(entry, (a & MAX, b & MAX), (bad,))
        assert probe(lean, ir, entry, [case]) == [expected(case)], name
    return len(swaps)


def controls_retained(certify_export, observe, work, original):
    pairs = [(0, 0), (2, -1), (MINIMUM, MAXIMUM)]
    for a, b in pairs:
        assert observe(original, 'compare_value', a, b) == [
            a & MAX, b & MAX, int(a > b), a & MAX, b & MAX, a & MAX, b & MAX]
    for formal, other, want in [('v1', 'v2', [2, 1, 1, 1, 1, 2, 1]), ('v2', 'v1', [2, 1, 1, 2, 2, 2, 1])]:
        altered = work / f'clobbered-worker-{formal}.vive'
        altered.write_text(change_worker_exit(original.read_text(), rf'\1set v0 _s2\n\1set {formal} {other}',
                                             mutable_formal=formal))
        certify_export(altered, 'compare_value', 'value', 'shared',
                       reject_prefix=SHARED_WORKER_REFUSAL)
        # The ordinary result and unrelated caller inputs stay correct. Only a
        # restored copy changes, so output-only tests cannot detect either mutant.
        assert observe(altered, 'compare_value', 2, 1) == want
    return len(pairs)


def controls_branch_retained(certify_export, observe, work, original):
    entry = 'compare_branch'
    # Distinct words on both paths expose a wrong copy even on the false edge;
    # equality also guards the strict comparison independently.
    cases = [(MAXIMUM, MINIMUM, 17), (MINIMUM, MAXIMUM, 29), (MAXIMUM, MAXIMUM, 29)]
    def frame(a, b, result):
        return [a & MAX, b & MAX, result, a & MAX, b & MAX, a & MAX, b & MAX]
    for a, b, result in cases:
        assert observe(original, entry, a, b) == frame(a, b, result)

    source = original.read_text()
    for exit_word, formal, other, slot in [(17, 'v1', 'v2', 3), (29, 'v2', 'v1', 4)]:
        altered = work / f'clobbered-branch-{exit_word}-{formal}.vive'
        altered.write_text(change_worker_exit(source, rf'\g<0>\n\1set {formal} {other}',
                                              mutable_formal=formal, output_operand=str(exit_word)))
        # Successful Reference execution proves admission. The public result is
        # unchanged on both paths; only the selected exit corrupts one passed slot.
        for a, b, result in cases[:2]:
            want = frame(a, b, result)
            if result == exit_word:
                want[slot] = (b if slot == 3 else a) & MAX
            assert observe(altered, entry, a, b) == want, (altered, a, b, want)
        certify_export(altered, entry, 'branch', 'shared',
                       reject_prefix=SHARED_WORKER_REFUSAL + ': retained input changed')
    return len(cases)


def controls_join(lean, certify_export, work):
    ir = work / 'separate-return.vive'
    entry = 'compare_separate'
    command(lean, '--run', '--', 'SurfaceMain.lean', 'emit-core-export', SOURCE,
            '--entry', entry, '--export-name', entry, '--calls', 'inline', '--output', ir)
    certify_export(ir, entry, 'branch', 'inline')
    certify_export(ir, entry, 'join', 'inline', reject_prefix='inline branch proof requires a shared read')
    cases = [Case(entry, (0, 0), (29,)), Case(entry, (2, 1), (17,))]
    assert probe(lean, ir, entry, cases) == [expected(case) for case in cases]
    return len(cases)


def verify(lean, work):
    certify_export, observe, axioms_report = prepare_projection(lean, work)
    source_rows = surface(lean)
    inline_frames = shared_frames = reference_rows = native_rows = 0
    exports = {}
    for kind in RESULTS:
        entry = 'compare_' + kind
        cases = [Case(entry, (a & MAX, b & MAX), (want,)) for a, b, want in signed_cases(kind)]
        for mode in (('inline',) if kind == 'join' else ('inline', 'shared')):
            directory = work / f'{kind}-{mode}'
            directory.mkdir()
            ir = directory / 'generated.vive'
            command(lean, '--run', '--', 'SurfaceMain.lean', 'emit-core-export', SOURCE,
                    '--entry', entry, '--export-name', entry, '--calls', mode, '--output', ir)
            exports[kind, mode] = ir
            inline, shared = certify_export(ir, entry, kind, mode)
            inline_frames += inline
            shared_frames += shared
            for case, observed in zip(cases, probe(lean, ir, entry, cases), strict=True):
                assert observed == expected(case), (kind, mode, case, observed)
                reference_rows += 1
            native = export(lean, ir, entry, directory)
            for opt in ('-O0', '-O2'):
                image, _, _ = build(native, opt)
                word_call(getattr(image, 'vive_wide_' + entry), cases, 1)
                native_rows += len(cases)
    mutants = controls(lean, certify_export, work, exports)
    shape_rows = controls_join(lean, certify_export, work)
    shared_rows = controls_retained(certify_export, observe, work, exports['value', 'shared'])
    shared_rows += controls_branch_retained(certify_export, observe, work, exports['branch', 'shared'])
    print(axioms_report)
    print(f'Signed predicate: {source_rows} Surface-driver, {reference_rows} checked Core Reference, '
          f'{native_rows} native; {len(exports)} certified shapes, {inline_frames} complete inline frames, '
          f'{shared_frames} complete shared frames; '
          f'{mutants} wrong-result mutants; two-way join fence ({shape_rows} observations); '
          f'{shared_rows} full-slot positives and four retained-input mutants (two branch-specific)')


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit('usage: python3 -B check_signed_predicate.py LEAN (assertions enabled)')
    with tempfile.TemporaryDirectory(prefix='vive-signed-predicate-') as temporary:
        verify(Path(sys.argv[1]).resolve(), Path(temporary))
