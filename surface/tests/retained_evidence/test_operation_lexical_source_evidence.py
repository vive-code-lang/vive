"""Parsed source evidence preserves semantic bindings, source maps and refusals."""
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


class LexicalSourceEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads((ROOT / 'docs/research/results/operation-lexical-source-selector.json').read_text())

    def test_both_separate_source_runs_preserve_every_command_and_observation(self):
        validate(self.record, source='selector')
        replay = json.loads((ROOT / 'docs/research/results/operation-lexical-source-explicit.json').read_text())
        self.assertEqual(replay['status'], 'passed')
        self.assertEqual(replay['base_report'], 'docs/research/results/operation-lexical-source-selector.json')
        self.assertEqual(replay['source_kind'], 'explicit-exits')
        self.assertEqual(replay['map_profiles'], sorted(self.record['source_maps']))
        self.assertEqual(replay['emitted_c_equal_bytes'], {c['label'].removesuffix('-export'): c['stdout_bytes']
            for c in self.record['commands'] if c['label'].endswith('-export')})
        explicit = {**self.record, 'source_kind': replay['source_kind'],
                    'source_maps': {k: replay['source_map'] for k in replay['map_profiles']}}
        validate(explicit, source='explicit-exits')

    def test_hidden_capture_wrong_field_order_or_lost_source_refusal_rejects(self):
        for kind in ('lost-dependency', 'swapped-fields', 'lost-source-map', 'no-public-refusal', 'wrong-handler'):
            record = deepcopy(self.record)
            if kind == 'lost-dependency': record['contracts']['baseline']['resolved_calls'][0]['ambient_before'] = []
            elif kind == 'swapped-fields': record['contracts']['baseline']['result_fields'].reverse()
            elif kind == 'lost-source-map': record['source_maps']['baseline'].pop()
            elif kind == 'no-public-refusal':
                record['commands'] = [c for c in record['commands'] if c['label'] != 'baseline-public-refusal']
            else: record['contracts']['baseline']['resolved_calls'][3]['operation'] = 'on_retired'
            with self.subTest(kind=kind), self.assertRaises((AssertionError, KeyError)):
                validate(record, source='selector')

    def test_d59_replays_keep_both_sources_and_all_four_public_receivers(self):
        replay = json.loads((ROOT / 'docs/research/results/operation-lexical-d59-replay.json').read_text())
        self.assertEqual(replay['status'], 'passed')
        self.assertEqual([r['profile'] for r in replay['profiles']],
                         ['selector', 'explicit', 'public', 'generation', 'forced', 'boundary'])
        for row in replay['profiles']:
            name = row['profile']
            run = json.loads((ROOT / row['base_report']).read_text())
            if name == 'explicit':
                delta = run
                run = {**self.record, 'source_kind': delta['source_kind'],
                       'source_maps': {k: delta['source_map'] for k in delta['map_profiles']}}
            run.update(source_revision=replay['source_and_tools'], core_tools_built_from=replay['source_and_tools'])
            self.assertEqual(row['update_legacy_source'], name == 'public')
            if name in ('selector', 'explicit'):
                validate(run, source='selector' if name == 'selector' else 'explicit-exits')
                self.assertEqual(row['emitted_c_equal_bytes'], {c['label'].removesuffix('-export'): c['stdout_bytes']
                    for c in run['commands'] if c['label'].endswith('-export')})
            elif name == 'public':
                run['legacy']['source_revision'] = replay['source_and_tools']; validate_source(run)
            elif name == 'boundary': boundary(run, frame_details=True, public_source=True)
            elif name == 'forced': forced(run, source=True, provider_scoped=True, public_source=True)
            else: settlement(run, planned=True, generation=True, source='generation',
                             provider_scoped=True, public_source=True)


if __name__ == '__main__':
    unittest.main()
