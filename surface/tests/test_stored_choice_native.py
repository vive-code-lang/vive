"""Retained physical observations do not imply Surface or inline admission."""
from copy import deepcopy
import json
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[2]
CASES = json.loads((ROOT / 'surface/tests/resources/stored-choice/native-cases.json').read_text())
REPORT = ROOT / 'docs/research/results/stored-choice-native.json'


def validate(data):
    assert data['status'] == 'passed' and data['working_changes'] == []
    assert data['source_revision'] == data['core_tools_built_from']
    assert re.fullmatch('[0-9a-f]{40}', data['source_revision'])
    assert data['route'] == 'ordinary Core control; no Surface storage lowering'
    assert data['limits'] == CASES['limits']
    assert not data['reference_execution'] and not data['surface_storage_admission']
    assert (data['native_observations'], data['mutation_observations'], data['wrong_values_detected']) == (18, 18, 12)
    receipts = {c['label']: c for c in data['commands']}
    assert len(receipts) == len(data['commands']) == 19
    assert all(c['exit_code'] == 0 and not c['stderr'] for c in receipts.values())
    queries = []
    for engine in ('interpreted', 'compiled'):
        command = receipts['provider-' + engine]
        assert command['argv'] == ['$VIVE_ROOT/surface/vive', 'core-api',
            '$VIVE_ROOT/core/bench/resource/escaping-choice/client.vive', '--core-query', engine, '--lake', '$LAKE']
        queries.append(json.loads(command['stdout']))
    assert queries[0] == queries[1] and data['declarations_agree']
    procedures = {p['name']: p for p in queries[0]['procedures']}
    assert 'produce' not in procedures and 'singleton' not in procedures
    assert [(f['name'], f['entry'], f['ok'], f['err']) for f in procedures['choose']['formals']] == [
        ('choice', True, False, False), ('first', False, True, False), ('second', False, False, True)]
    assert all(n['resource'] and not n['constructible'] and not n['hostOwned'] for n in queries[0]['nominals'])
    seen = set()
    for run in data['runs']:
        variant, mode = run['variant'], run['mode']
        assert variant in ('baseline', CASES['mutation']['id']) and mode in ('O0', 'O2', 'sanitized')
        assert (variant, mode) not in seen
        seen.add((variant, mode))
        receipt = receipts[variant + '-' + mode + '-run']
        assert receipt['argv'] == ['$RUNS/' + variant + '/' + mode]
        assert receipt['stdin'] == ''.join(' '.join(map(str, c['input'])) + '\n' for c in CASES['cases'])
        rows = [list(map(int, line.split())) for line in receipt['stdout'].splitlines()]
        assert rows == run['observations'] and len(rows) == len(CASES['cases'])
        differing = []
        for case, actual in zip(CASES['cases'], rows, strict=True):
            expected = case['expected']
            if actual != expected: differing.append(case['id'])
            if variant == 'baseline' or case['id'] in CASES['mutation']['unchanged_cases']:
                assert actual == expected
            else:
                assert actual[1] != expected[1] and actual[:1] + actual[2:] == expected[:1] + expected[2:]
        assert differing == run['mismatched_cases'] == ([] if variant == 'baseline' else CASES['mutation']['changed_cases'])
        assert receipts[variant + '-export']['stdout_bytes'] > 0
        build = receipts[variant + '-' + mode + '-build']['argv']
        assert build[0] == 'clang-18' and build[-1] == receipt['argv'][0]
        if mode == 'sanitized':
            assert '-fsanitize=address,undefined' in build and '-fno-sanitize-recover=all' in build
    assert len(seen) == 6


class StoredChoiceNative(unittest.TestCase):
    def test_current_core_replay_retains_exact_observations(self):
        replay = json.loads((ROOT / 'docs/research/results/stored-choice-reconciled.json').read_text())
        self.assertEqual(replay['status'], 'passed')
        data = json.loads((ROOT / replay['base_report']).read_text())
        data.update(source_revision=replay['source_and_tools'], core_tools_built_from=replay['source_and_tools'])
        validate(data)

    def test_actual_queries_and_six_profile_runs(self):
        validate(json.loads(REPORT.read_text()))

    def test_forged_admission_missing_receipts_and_changed_custody_fail(self):
        for defect in ('admission', 'missing', 'allocation', 'refusal'):
            data = deepcopy(json.loads(REPORT.read_text()))
            if defect == 'admission': data['surface_storage_admission'] = True
            elif defect == 'missing': data['commands'].pop()
            elif defect == 'allocation': data['runs'][0]['observations'][0][2] = 0
            else: data['runs'][0]['observations'][-1][1] = 0
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                validate(data)


if __name__ == '__main__':
    unittest.main()
