"""Direct entry preserves private visibility and all independent behavior controls."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.operations.whole_read.lexical.evidence import validate

ROOT = Path(__file__).resolve().parents[2]
RESULTS = ROOT / 'docs/research/results'


def expand(row):
    base = json.loads((ROOT / row['base_report']).read_text())
    if row['profile'] == 'explicit':
        delta = base; base = json.loads((ROOT / delta['base_report']).read_text())
        base.update(source_kind=delta['source_kind'], source_maps={k: delta['source_map'] for k in delta['map_profiles']})
    assert set(row['remove_top_level']) <= {'source_kind', 'source_maps'}
    assert set(row['replace_top_level']) <= {'source_revision', 'core_tools_built_from', 'contracts',
                                           'route', 'direct_entry', 'entry_layout', 'core_control'}
    replacements = {c['label']: c for c in row['replace_commands']}
    assert len(replacements) == len(row['replace_commands'])
    assert all(n.endswith(('-check', '-export')) for n in replacements)
    assert all(n.endswith(('-query', '-public-refusal')) for n in row['remove_commands'])
    record = {k: v for k, v in base.items() if k not in row['remove_top_level']}
    record.update(row['replace_top_level'])
    record['commands'] = [replacements.get(c['label'], c) for c in base['commands'] if c['label'] not in row['remove_commands']]
    return record


class LexicalDirect(unittest.TestCase):
    def test_three_complete_receivers_keep_private_source_and_exact_observations(self):
        data = json.loads((RESULTS / 'operation-lexical-direct.json').read_text())
        self.assertEqual(data['status'], 'passed')
        self.assertEqual([r['profile'] for r in data['profiles']], ['selector', 'explicit', 'core'])
        pins = set()
        for row in data['profiles']:
            record = expand(row); pins.add(record['source_revision'])
            validate(record, source={'selector': 'selector', 'explicit': 'explicit-exits', 'core': None}[row['profile']],
                     compact_core=row['profile'] == 'core')
            if row['profile'] != 'core':
                self.assertEqual(data['emitted_c_equal_between_sources'], {
                    c['label'].removesuffix('-export'): c['stdout_bytes']
                    for c in record['commands'] if c['label'].endswith('-export')})
        self.assertEqual(len(pins), 1)

    def test_separate_module_attempt_still_refuses_private_calls(self):
        failed = json.loads((RESULTS / 'operation-lexical-direct-visibility.json').read_text())
        self.assertEqual(failed['status'], 'expected-private-boundary-refusals')
        self.assertEqual([r['source'] for r in failed['cases']], ['selector', 'explicit'])
        for row in failed['cases']:
            self.assertEqual(row['source_revision'], row['core_tools_built_from'])
            receipt = row['receipt']
            self.assertEqual(receipt['argv'], ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', '$RUNS/baseline/entry.vive'])
            self.assertNotEqual(receipt['exit_code'], 0)
            self.assertEqual(receipt['stdout'], '')
            self.assertEqual(receipt['stderr'], "$RUNS/baseline/entry.vive:11: procedure 'surface_finish' is private to its module\n")

    def test_public_visibility_or_missing_native_refusal_receipt_is_rejected(self):
        row = json.loads((RESULTS / 'operation-lexical-direct.json').read_text())['profiles'][0]
        for kind in ('public', 'missing-refusal', 'fake-colocation'):
            record = deepcopy(expand(row))
            if kind == 'public': record['contracts']['baseline']['public'] = True
            elif kind == 'fake-colocation': record['entry_layout'] = 'public export'
            else: record['commands'] = [c for c in record['commands'] if c['label'] != 'ready-refuses-sanitized-run']
            with self.subTest(kind=kind), self.assertRaises((AssertionError, KeyError)):
                validate(record, source='selector')


if __name__ == '__main__':
    unittest.main()
