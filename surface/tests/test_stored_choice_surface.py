"""Frozen native oracles qualify the existing opaque-owner Surface control."""
from copy import deepcopy
import json
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[2]
HERE = ROOT / 'surface/tests/resources/stored-choice'
CASES = json.loads((HERE / 'surface/cases.json').read_text())
NATIVE = json.loads((HERE / 'native-cases.json').read_text())
REPORT = ROOT / 'docs/research/results/stored-choice-surface.json'


def validate(data):
    assert data['status'] == 'passed' and data['working_changes'] == []
    assert data['source_revision'] == data['core_tools_built_from']
    assert re.fullmatch('[0-9a-f]{40}', data['source_revision'])
    assert data['route'] == 'normal Surface CLI through existing opaque owner profile'
    assert data['native_execution'] and not data['reference_execution'] and not data['general_stored_sum_admission']
    assert data['limits'] == CASES['limits']
    assert [data[k] for k in ('baseline_observations', 'wrong_value_control_calls',
                             'wrong_values_detected', 'trap_control_calls', 'two_held_traps')] == [36, 36, 24, 36, 24]
    receipts = {c['label']: c for c in data['commands']}
    assert len(receipts) == len(data['commands']) == 62
    assert [(r['id'], r['diagnostic']['code']) for r in data['refusals']] == [(c['id'], c['code']) for c in CASES['rejections']]
    for case in CASES['rejections']:
        row = receipts[case['id']]
        assert row['exit_code'] == 2 and not row['stdout']
        assert json.loads(row['stderr'])['diagnostic']['code'] == case['code']
    expected_inputs = ''.join(' '.join(map(str, c['input'])) + '\n' for c in NATIVE['cases'])
    variants = {c['id']: c for c in CASES['variants']}
    seen = set()
    for run in data['runs']:
        variant, strategy, mode = (run[k] for k in ('variant', 'strategy', 'mode'))
        assert variant in variants and strategy in CASES['strategies'] and mode in ('O0', 'O2', 'sanitized')
        assert (variant, strategy, mode) not in seen
        seen.add((variant, strategy, mode))
        label = variant + '-' + strategy
        assert json.loads(receipts[variant + '-surface-check']['stdout'])['core_admission'] == 'not-run'
        emit = receipts[label + '-emit']['argv']
        assert emit[:2] == ['$VIVE_ROOT/surface/vive', 'emit-core-export']
        assert emit[emit.index('--calls') + 1] == strategy and '--map' in emit
        assert receipts[label + '-core']['exit_code'] == 0
        export = receipts[label + '-export']
        assert export['exit_code'] == 0 and export['stdout_bytes'] > 0
        assert export['argv'][-2:] == ['--trust-foreign-module', '$VIVE_ROOT/core/bench/resource/escaping-choice/handles.vive']
        build, observed = (receipts[label + '-' + mode + '-' + suffix] for suffix in ('build', 'run'))
        assert build['exit_code'] == observed['exit_code'] == 0 and not build['stderr'] and not observed['stderr']
        assert observed['stdin'] == expected_inputs and observed['argv'] == [build['argv'][-1]]
        if mode == 'sanitized':
            assert '-fsanitize=address,undefined' in build['argv'] and '-fno-sanitize-recover=all' in build['argv']
        rows = [list(map(int, line.split())) for line in observed['stdout'].splitlines()]
        assert rows == run['observations'] and len(rows) == len(NATIVE['cases'])
        case = variants[variant]
        changed = case.get('trap_cases', case.get('changed_cases', []))
        assert run['changed_cases'] == changed
        for item, row in zip(NATIVE['cases'], rows, strict=True):
            expected = item['expected']
            if item['id'] not in changed:
                assert row == expected
            elif variant == 'trap-with-two-held':
                assert row == [0, 2**64-1, *expected[2:]]
            else:
                assert row[1] != expected[1] and row[:1] + row[2:] == expected[:1] + expected[2:]
    assert len(seen) == 18


class StoredChoiceSurface(unittest.TestCase):
    def test_current_core_replay_preserves_all_public_native_receipts(self):
        replay = json.loads((ROOT / 'docs/research/results/stored-choice-backend-reconciled.json').read_text())
        self.assertEqual(replay['status'], 'passed')
        self.assertRegex(replay['source_and_tools'], r'^[0-9a-f]{40}$')
        row = replay['runs'][0]
        self.assertEqual(row['profile'], 'surface')
        data = json.loads((ROOT / row['base_report']).read_text())
        data.update(source_revision=replay['source_and_tools'], core_tools_built_from=replay['source_and_tools'])
        validate(data)
        self.assertEqual(row['command_count'], len(data['commands']))
        self.assertEqual(len(replay['identical_emitted_c_bytes']), 6)
        self.assertEqual(sorted(replay['identical_emitted_c_bytes'].values()),
                         sorted(c['stdout_bytes'] for c in data['commands'] if c['label'].endswith('-export')))
        row = replay['runs'][1]
        self.assertEqual(row['profile'], 'declaration-status')
        self.assertEqual(row['command_count'], 31)
        self.assertEqual(len(json.loads((ROOT / row['base_report']).read_text())['commands']), 31)

    def test_both_public_lowering_strategies_match_physical_observations(self):
        validate(json.loads(REPORT.read_text()))

    def test_false_admission_missing_refusals_wrong_payload_and_cleanup_fail(self):
        for defect in ('admission', 'missing', 'payload', 'order'):
            data = deepcopy(json.loads(REPORT.read_text()))
            if defect == 'admission': data['general_stored_sum_admission'] = True
            elif defect == 'missing': data['commands'].pop()
            elif defect == 'payload': data['runs'][0]['observations'][0][1] = 0
            else: data['runs'][-1]['observations'][0][-1] = 12
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                validate(data)


if __name__ == '__main__':
    unittest.main()
