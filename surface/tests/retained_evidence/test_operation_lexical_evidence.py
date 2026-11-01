"""Lexical qualification cannot omit custody observations or claim source admission."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.operations.whole_read.lexical.evidence import validate
from surface.tests.operations.settlement.evidence import validate as settlement
from surface.tests.operations.settlement.nested.continuations import validate as forced
from surface.tests.operations.settlement.nested.source.integration.public_evidence import validate_source
from surface.tests.retained_evidence.test_operation_whole_read_boundary import validate as boundary

ROOT = Path(__file__).resolve().parents[3]


class LexicalEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads((ROOT / 'docs/research/results/operation-lexical-plan.json').read_text())

    def test_all_actual_queries_frames_refusals_and_native_modes(self):
        validate(self.record)

    def test_extracted_native_renderer_preserves_complete_receipts(self):
        replay = json.loads((ROOT / 'docs/research/results/operation-lexical-renderer-replay.json').read_text())
        self.assertEqual(replay['status'], 'passed')
        self.assertEqual(replay['base_report'], 'docs/research/results/operation-lexical-plan.json')
        self.assertEqual(set(replay['replace_top_level']), {'source_revision', 'core_tools_built_from'})
        validate({**self.record, **replay['replace_top_level']})
        self.assertEqual(replay['emitted_c_equal_bytes'], {
            c['label'].removesuffix('-export'): c['stdout_bytes']
            for c in self.record['commands'] if c['label'].endswith('-export')})

    def test_unchanged_public_routes_have_fresh_complete_receipts(self):
        replay = json.loads((ROOT / 'docs/research/results/operation-lexical-public-regression.json').read_text())
        self.assertEqual(replay['status'], 'passed')
        self.assertEqual(replay['working_changes'], [])
        self.assertEqual(replay['source_and_tools'], self.record['source_revision'])
        self.assertEqual([r['profile'] for r in replay['profiles']], ['generation', 'forced', 'tools', 'boundary'])
        for row in replay['profiles']:
            name = row['profile']
            self.assertEqual(set(row), {'profile', 'base_report', 'update_legacy_source'})
            self.assertEqual(row['update_legacy_source'], name == 'tools')
            path = ('docs/research/results/operation-composition-public-boundaries.json' if name == 'boundary'
                    else 'docs/spec/results/nested-public/' + name + '.json')
            self.assertEqual(row['base_report'], path)
            run = json.loads((ROOT / path).read_text())
            run.update(source_revision=replay['source_and_tools'], core_tools_built_from=replay['source_and_tools'])
            if name == 'tools':
                run['legacy']['source_revision'] = replay['source_and_tools']; validate_source(run)
            elif name == 'boundary': boundary(run, frame_details=True, public_source=True)
            elif name == 'forced': forced(run, source=True, provider_scoped=True, public_source=True)
            else: settlement(run, planned=True, generation=True, source='generation',
                             provider_scoped=True, public_source=True)

    def test_removed_live_frame_wrong_refusal_and_false_admission_reject(self):
        for kind in ('no-frame', 'lost-ack', 'wrong-refusal', 'no-sanitizer', 'public-admission'):
            record = deepcopy(self.record)
            if kind == 'no-frame':
                row = next(c for c in record['commands'] if c['label'] == 'baseline-reference')
                row['stdout'] = row['stdout'].replace('on_ready slot=slice(0,0)', '-')
            elif kind == 'lost-ack': record['contracts']['baseline'][3]['entry'] = False
            elif kind == 'wrong-refusal':
                row = next(c for c in record['commands'] if c['label'] == 'late-refuses-reference')
                row['stdout'] = row['stdout'].replace('\tfalse\t', '\ttrue\t')
            elif kind == 'no-sanitizer':
                record['commands'] = [c for c in record['commands'] if c['label'] != 'baseline-sanitized-run']
            else: record['public_admission'] = True
            with self.subTest(kind=kind), self.assertRaises((AssertionError, KeyError)):
                validate(record)


if __name__ == '__main__':
    unittest.main()
