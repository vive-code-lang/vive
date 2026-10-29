"""Provider-edit evidence must retain wrong values, changed dependencies and duties."""
from copy import deepcopy
import json
from pathlib import Path
import re
import unittest

from surface.tests.operations.retire.evidence import commands, passed
from surface.tests.operations.whole_read.lexical.source.edits.check import expected_rows, source_text
from surface.tests.operations.whole_read.lexical.check import PROFILES, ENVIRONMENT

ROOT = Path(__file__).resolve().parents[2]
BASE = '$VIVE_ROOT/core/.lake/build/bin/'
PEER = '$VIVE_ROOT/core/bench/resource/read-continuations/'


def validate(record, *, module_source=False, public_source=False):
    corpus = json.loads((ROOT / 'surface/tests/operations/whole_read/lexical/source/edits/cases.json').read_text())
    original = json.loads((ROOT / 'docs/research/results/operation-lexical-source-selector.json').read_text())
    base = json.loads((ROOT / corpus['baseline']).read_text())['runs'][0]
    assert record['status'] == 'passed' and record['working_changes'] == []
    assert record['source_revision'] == record['core_tools_built_from']
    assert re.fullmatch('[0-9a-f]{40}', record['source_revision'])
    assert record['public_admission'] is public_source and not record['physical_adapter']
    if public_source:
        assert record['route'] == 'normal public CLI'
    elif module_source:
        assert record['route'] == 'opt-in module graph; default CLI remains closed'
    else:
        assert 'route' not in record
    assert record['environment'] == ENVIRONMENT and record['limits'] == corpus['limits']
    assert record['cases'] == corpus['cases'] and record['counts'] == dict(reference=280, native=840)
    receipts = commands(record, 'label'); wanted = set()

    def row(label, argv, expected=0):
        wanted.add(label); item = receipts[label]; assert item['argv'] == argv
        if expected == 0: passed(item)
        else: assert item['exit_code'] == expected and not item['stdout'] and item['stderr']
        return item

    assert 'clang version 18' in row('clang-version', ['clang-18', '--version'])['stdout'].lower()
    baseline_query = json.loads(next(c['stdout'] for c in original['commands'] if c['label'] == 'baseline-query'))
    successes = {c['id'] for c in corpus['cases'] if 'refusal' not in c}
    assert set(record['contracts']) == set(record['source_maps']) == set(record['execution_routes']) == successes
    assert record['refusals'] == {
        'rename-unrepaired': dict(code='S_LEX_RETURN', message='outer ok frame differs from return at 5:14', line=7, column=14),
        'retained-unhandled': dict(code='S_LEX_RETURN', message='outer err frame differs from return at 5:14', line=10, column=12)}
    for case in corpus['cases']:
        key = case['id']; expected_query = deepcopy(baseline_query)
        ready = next(p for p in expected_query['procedures'] if p['name'] == 'on_ready')['formals']
        late = next(p for p in expected_query['procedures'] if p['name'] == 'late_ack')['formals']
        if key.startswith('reorder-'): ready[3:] = reversed(ready[3:])
        elif key.startswith('rename-'): next(f for f in ready if f['name'] == 'identity')['name'] = 'generation'
        elif key == 'ambient-input': late.append(dict(name='context', ty={'kind': 'buffer', 'element': {'kind': 'word'}},
            loanFrom=None, entry=True, ok=True, err=True))
        elif key.startswith('retained-'):
            next(f for p in expected_query['procedures'] if p['name'] == 'on_late'
                 for f in p['formals'] if f['name'] == 'data')['err'] = True
        for engine in ('interpreted', 'compiled'):
            query = json.loads(row(key + '-' + engine + '-query', ['$VIVE_ROOT/surface/vive', 'core-api',
                '$RUNS/provider.vive', '--core-query', engine, '--lake', '$LAKE'])['stdout'])
            assert query == expected_query
        def cli(action, *extra):
            return ['$VIVE_ROOT/surface/vive', action, '$RUNS/candidate.vive', *extra, '--core-library',
                    '$RUNS/provider.vive', '--core-query', 'compiled', '--lake', '$LAKE']
        if 'refusal' in case:
            if public_source:
                failure = json.loads(row(key + '-surface-refusal', cli('check'), 2)['stderr'])
                assert failure['diagnostic'] == dict(record['refusals'][key], source='candidate.vive')
            continue
        contract = record['contracts'][key]; expected = deepcopy(original['contracts']['baseline'])
        if module_source:
            expected.update(admission='experimental-private-lexical-continuation',
                            cleanup='no synthesized trap, cancellation, wait or finalizer')
        if public_source:
            expected.pop('experimental')
            expected.update(admission='private-lexical-operation-continuation', source_form='lexical continuation',
                cleanup='no synthesized trap, cancellation, wait or finalizer',
                limits='One private standalone unit; no stored outcome, provider-behavior freshness or host grant.')
        calls = expected['resolved_calls']
        if key.startswith('reorder-'): calls[3]['bindings'][3:] = reversed(calls[3]['bindings'][3:])
        elif key == 'rename-repaired':
            next(b for b in calls[3]['bindings'] if b['formal'] == 'identity')['formal'] = 'generation'
        elif key == 'ambient-input':
            calls[1]['bindings'].append(dict(formal='context', actual='data', core_type='buffer<word>',
                anchor=None, entry=True, ok=True, err=True)); calls[1]['ambient_before'] = []
        elif key == 'swap-source-outputs':
            for binding in calls[3]['bindings']:
                if binding['formal'] in ('identity', 'payload'):
                    binding['actual'] = {'identity': 'payload', 'payload': 'identity'}[binding['formal']]
        elif key == 'retained-handled':
            next(b for b in calls[5]['bindings'] if b['formal'] == 'data')['err'] = True
            calls[5]['ordinary_exits']['err'] = ['data', 'slot']
            second = deepcopy(calls[4]); second['path'] = ['ok', 0, 'err', 0, 'err', 0]
            calls.insert(6, second)
        assert contract == expected
        if public_source:
            checked = json.loads(row(key + '-surface-check', cli('check'))['stdout'])
            assert checked == dict(status='checked', profile='scalar-0', functions=1, core_admission='not-run',
                                   private_unit_profile='private-lexical-operation-continuation')
            context = json.loads(row(key + '-context', ['$VIVE_ROOT/.venv/bin/python',
                '$VIVE_ROOT/surface/tools/context.py', '$RUNS/candidate.vive', '--entry', 'finish',
                '--core-library', '$RUNS/provider.vive', '--lake', '$LAKE'])['stdout'])
            item = context['functions']['finish']
            assert {k: v for k, v in item.items() if k not in ('body', 'declaration', 'locations')} == contract
            assert item['declaration'] == source_text(key).split(';', 1)[1].strip()
            assert context['boundaries']['core_admission'] == 'not-run'
            assert row(key + '-surface-emit', cli('emit-core-unit', '--entry', 'finish',
                '--output', '$RUNS/fresh.vive', '--map', '$RUNS/' + key + '/map.json'))['stdout'] == ''
        route = ('baseline Core reused; fresh candidate contract is not the executed binding' if key == 'reorder-stale'
                 else 'freshly generated against current provider')
        assert record['execution_routes'][key] == route
        mappings = record['source_maps'][key]
        assert [m['core_line'] for m in mappings] == list(range(4, 43 if key == 'retained-handled' else 39))
        lines = source_text(key).splitlines()
        for item in mappings:
            assert item['source'] == 'candidate.vive'
            assert 0 < item['line'] <= len(lines) and 0 < item['column'] <= len(lines[item['line'] - 1])
        if key == 'baseline' and not public_source:
            refusal = row('baseline-public-refusal', ['$VIVE_ROOT/surface/vive', 'check', '$RUNS/candidate.vive',
                '--core-library', '$RUNS/provider.vive', '--core-query', 'compiled', '--lake', '$LAKE'], 2)
            assert json.loads(refusal['stderr'])['diagnostic']['code'] == 'S_SYNTAX'
        row(key + '-check', [BASE + 'vive', 'check', '$RUNS/entry.vive'])
        reference, native = expected_rows(base, key)
        assert row(key + '-reference', ['$LEAN', '--run', '$RUNS/' + key + '/Trace.lean', '$RUNS/entry.vive'])['stdout'] == reference
        exported = row(key + '-export', [BASE + 'nativeC', 'export', '$RUNS/entry.vive', 'probe', 'vive_finish_probe'])
        assert exported['stdout'] == 'Generated C remains outside Git.' and exported['stdout_bytes'] > 1000
        for profile, flags in PROFILES.items():
            binary = '$RUNS/' + key + '/' + profile
            row(key + '-' + profile + '-build', ['clang-18', '-std=c11', *flags, '-I', '$VIVE_ROOT/core/runtime',
                '-I', '$RUNS/' + key, PEER + 'host.c', '-o', binary])
            observed = row(key + '-' + profile + '-run', [binary])
            assert observed['stdin'] == base['inputs'] and observed['stdout'] == native
            assert len(native.splitlines()) == 40
            if key in ('reorder-stale', 'swap-source-outputs', 'retained-handled'): assert native != base['native']
    assert set(receipts) == wanted and len(wanted) == (105 if public_source else 83)


class LexicalProviderEdits(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads((ROOT / 'docs/research/results/operation-lexical-provider-edits.json').read_text())

    def test_actual_queries_repairs_wrong_values_and_retained_duty(self):
        validate(self.record)

    def test_missing_dependency_oracles_receipts_and_stale_context_are_rejected(self):
        for kind in ('hidden-input', 'lost-duty', 'original-for-wrong', 'missing-second-entry', 'fresh-for-stale', 'no-sanitizer'):
            record = deepcopy(self.record)
            if kind == 'hidden-input': record['contracts']['ambient-input']['resolved_calls'][1]['bindings'].pop()
            elif kind == 'lost-duty': record['contracts']['retained-handled']['resolved_calls'][5]['ordinary_exits']['err'] = ['slot']
            elif kind == 'original-for-wrong':
                old = next(c for c in record['commands'] if c['label'] == 'baseline-clang_O2-run')['stdout']
                next(c for c in record['commands'] if c['label'] == 'reorder-stale-clang_O2-run')['stdout'] = old
            elif kind == 'missing-second-entry':
                c = next(c for c in record['commands'] if c['label'] == 'retained-handled-reference')
                c['stdout'] = c['stdout'].replace('; on_retired slot=slice(0,0) data=buffer(0)', '')
            elif kind == 'fresh-for-stale': record['execution_routes']['reorder-stale'] = record['execution_routes']['baseline']
            else: record['commands'] = [c for c in record['commands'] if c['label'] != 'ambient-input-sanitized-run']
            with self.subTest(kind=kind), self.assertRaises((AssertionError, KeyError)):
                validate(record)


if __name__ == '__main__':
    unittest.main()
