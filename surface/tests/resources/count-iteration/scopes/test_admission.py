"""Pure receiver checks. Handcrafted records are never qualification evidence."""
from copy import deepcopy
import importlib.util
import json
from pathlib import Path
import tempfile
import types
import unittest
from unittest.mock import patch

source = Path(__file__).with_name('admission.py')
if not source.is_file():
    root = next(p for p in Path(__file__).resolve().parents if (p / 'surface/vive').is_file())
    source = root / 'surface/tests/resources/count-iteration/scopes/admission.py'
spec = importlib.util.spec_from_file_location('r2_admission_draft', source)
admission = importlib.util.module_from_spec(spec)
spec.loader.exec_module(admission)


def units():
    # No Git, Source, Core, library query or subprocess. Runtime uses Git objects.
    return admission.fixture_inventory(lambda revision, path: (admission.ROOT / path).read_bytes())


def build():
    return dict(status='built-current-integrated-Core', source_revision=admission.CORE_BUILD,
        actual_core_tools_built_from=admission.CORE_BUILD, core_tree=admission.CORE_TREE,
        targets=admission.TARGETS.copy(), failures=[], commands=[dict(target=n,
            argv=['UNIT_LAKE', 'build', n], outcome='completed', returncode=0) for n in admission.TARGETS])


def records():
    """A single synthetic refusal, specifically not a Source observation."""
    plan = [dict(id='UNIT-U01', kind='check', argv=['UNIT_TOOL'], unit='UNIT-U01',
                 code='S_SCOPE', anchor=[12, 5])]
    actual = dict(id='UNIT-U01', argv=['UNIT_TOOL'], code='S_SCOPE', outcome='completed',
        returncode=2, stdout='', stderr=json.dumps(dict(status='rejected',
        diagnostic=dict(code='S_SCOPE', line=12, column=5))), products=[])
    data = dict(format='harness-only-synthetic-record-not-qualification', phase='candidate',
        source_revision='1' * 40, core_tools_built_from=admission.CORE_BUILD,
        core_build_report=build(), runtime_attempted=False, planned_actors=deepcopy(plan),
        core_source_review=dict(revision='1' * 40, paths=admission.CORE_DELTA_PATHS.copy()),
        unit_ids=['UNIT-U01'], commands=[actual], counts={'check': 1}, failures=[], first_failure=None,
        tool_files={'UNIT_PATH_' + str(i): [1, 2, 3, 4, 5] for i in range(8)})
    return data, plan


class AdmissionPreflight(unittest.TestCase):
    def test_source_inventory_and_addition_deduplication(self):
        rows = units()
        self.assertEqual(len(rows), 50)
        selected = [r for r in rows if r['category'] == 'eligible']
        self.assertEqual(len(selected), 18)
        self.assertEqual(sum(len(r['entries']) for r in selected), 24)
        self.assertEqual(sum(r['id'].startswith('worker-') for r in selected), 2)
        self.assertTrue(all('@POLICY@' not in r['text'] for r in rows))
        self.assertEqual({r['id'][:3]: r['code'] for r in rows if r['category'] == 'negative'}, admission.CODES)

    def test_missing_case_or_manual_edit_anchor_fails(self):
        with patch.dict(admission.MODULES, {}, clear=True):
            with self.assertRaises(ValueError):
                units()
        markdown = (admission.ROOT / admission.PACKET / 'REFUSALS.md').read_text()
        with self.assertRaises(ValueError):
            admission.negatives(markdown.replace('continue;', 'CONTINUE_CHANGED'), 'UNIT_N09')

    def test_pinned_marker_location_and_legacy_baseline(self):
        for row in units():
            if row['category'] != 'marker':
                continue
            self.assertTrue(row['text'].splitlines()[11].startswith('    using '))
            self.assertIn('for ', row['text'].splitlines()[10])
            self.assertEqual(admission.expected_code(row, 'baseline'), 'S_SCOPE')
            self.assertEqual(admission.expected_code(row, 'candidate'), 'S_SCOPE')

    def test_two_phases_have_exact_declared_actor_counts(self):
        for phase, expected in [('baseline', 226), ('candidate', 322)]:
            with tempfile.TemporaryDirectory() as directory:
                r = object.__new__(admission.Receiver)
                r.out = Path(directory)
                r.args = types.SimpleNamespace(phase=phase, lake=Path('/UNIT/lake'))
                r.providers = {n: r.out / (n + '.vive') for n in ('reader', 'lease', 'retained')}
                r.units = units()
                for row in r.units:
                    row['source'] = r.out / (row['id'] + '.vive')
                plan = r.make_plan()
                self.assertEqual(len(plan), expected)
                self.assertEqual(len({s['id'] for s in plan}), expected)
                self.assertEqual(sum(s['kind'] == 'emit' for s in plan), 112)
                self.assertFalse(any('Reference' in s['id'] or 'native' in s['kind'] for s in plan))

    def test_declaration_codec_matches_public_entry_arity_and_result(self):
        for row in units():
            value = admission.public_api(row['text'], row['entries'])
            self.assertEqual(set(value['functions']), set(row['entries']))
            self.assertTrue(all(f['result'] == {'Result': ['Total', 'Code']} for f in value['functions'].values()))
        worker = next(r for r in units() if r['id'] == 'worker-keep')
        self.assertEqual(admission.public_api(worker['text'], worker['entries'])['functions']['via_worker']['parameters'],
                         [['limit', 'Count'], ['mode', 'Mode'], ['value', 'Byte']])

    def test_synthetic_seal_and_missing_case_actor_or_count(self):
        data, plan = records()
        self.assertTrue(admission.seal(data, plan))
        for mutate in (lambda d: d['unit_ids'].clear(), lambda d: d['commands'].clear(),
                       lambda d: d['counts'].update(check=0), lambda d: d.update(source_revision='abbreviated')):
            candidate = deepcopy(data); mutate(candidate)
            with self.assertRaises(ValueError): admission.seal(candidate, plan)

    def test_specific_diagnostic_and_span_cannot_be_weakened(self):
        for code, line in [('S_NAME', 12), ('S_SCOPE', 11)]:
            data, plan = records()
            data['commands'][0]['stderr'] = json.dumps(dict(status='rejected',
                diagnostic=dict(code=code, line=line, column=5)))
            with self.assertRaises(ValueError): admission.seal(data, plan)

    def test_refusal_publication_and_missing_emission_fail(self):
        data, plan = records()
        data['commands'][0]['products'] = [dict(path='UNIT_OUTPUT', regular=True, size=1)]
        with self.assertRaises(ValueError): admission.seal(data, plan)
        spec = dict(kind='emit', code=None)
        actual = dict(outcome='completed', returncode=0, stdout='', stderr='', products=[])
        with self.assertRaises(ValueError): admission.validate_outcome(spec, actual)

    def test_tool_provenance_missing_target_wrong_pin_or_runtime_claim_fails(self):
        for mutate in (lambda d: d['core_build_report']['commands'].pop(),
                       lambda d: d['core_build_report'].update(source_revision='0' * 40),
                       lambda d: d['tool_files'].clear(), lambda d: d.update(runtime_attempted=True)):
            data, plan = records(); mutate(data)
            with self.assertRaises(ValueError): admission.seal(data, plan)

    def test_duplicate_json_and_boolean_exit_do_not_pass(self):
        with self.assertRaises(ValueError): admission.decode('{"status":0,"status":1}')
        data, plan = records(); data['commands'][0]['returncode'] = False
        with self.assertRaises(ValueError): admission.seal(data, plan)


if __name__ == '__main__':
    unittest.main()
