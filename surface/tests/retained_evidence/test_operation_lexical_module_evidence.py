"""Module replays retain independent observations, private scope and exact routes."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.retained_evidence.test_operation_lexical_direct import expand
from surface.tests.operations.whole_read.lexical.evidence import validate
from surface.tests.operations.settlement.evidence import validate as settlement
from surface.tests.operations.settlement.nested.continuations import validate as forced
from surface.tests.operations.settlement.nested.source.integration.public_evidence import validate_source
from surface.tests.retained_evidence.test_operation_whole_read_boundary import validate as boundary
from surface.tests.retained_evidence.test_operation_lexical_provider_edits import validate as edits

ROOT = Path(__file__).resolve().parents[3]
RESULTS = ROOT / 'docs/research/results'


def module_replay(row, base):
    assert set(row['replace_top_level']) == {'source_revision', 'core_tools_built_from',
        'route', 'module_profile', 'module_snapshot'}
    assert row['contract_fields'] == dict(admission='experimental-private-lexical-continuation',
        cleanup='no synthesized trap, cancellation, wait or finalizer')
    record = expand(next(r for r in base['profiles'] if r['profile'] == row['base_profile']))
    record.update(row['replace_top_level'])
    record['contracts'] = {k: dict(v, **row['contract_fields']) for k, v in record['contracts'].items()}
    return record


class LexicalModuleEvidence(unittest.TestCase):
    def test_reviewed_replay_preserves_locations_and_actual_provider_edits(self):
        data = json.loads((RESULTS / 'operation-lexical-reviewed-modules.json').read_text())
        module = json.loads((ROOT / data['module_base']).read_text())
        base = json.loads((ROOT / module['base_report']).read_text())
        self.assertEqual(data['status'], 'passed')
        self.assertEqual([r['profile'] for r in data['profiles']], ['selector', 'explicit'])
        for row in data['profiles']:
            record = module_replay(next(r for r in module['profiles'] if r['profile'] == row['profile']), base)
            record.update(source_revision=data['source_and_tools'], core_tools_built_from=data['source_and_tools'],
                          context_locations=True)
            for context in record['module_snapshot']['contexts'].values():
                context.get('functions', context.get('operation_contracts'))['finish']['locations'] = row['locations']
            validate(record, source='selector' if row['profile'] == 'selector' else 'explicit-exits', module_source=True)
            self.assertEqual(row['emitted_c_equal_bytes'], {c['label'].removesuffix('-export'): c['stdout_bytes']
                for c in record['commands'] if c['label'].endswith('-export')})
        record = json.loads((ROOT / data['provider_edit_base']).read_text())
        record.update(source_revision=data['source_and_tools'], core_tools_built_from=data['source_and_tools'],
                      route='opt-in module graph; default CLI remains closed')
        record['contracts'] = {k: dict(v, **data['provider_contract_fields']) for k, v in record['contracts'].items()}
        edits(record, module_source=True)

    def test_module_runs_keep_all_qualified_receipts_and_contexts(self):
        data = json.loads((RESULTS / 'operation-lexical-modules.json').read_text())
        base = json.loads((ROOT / data['base_report']).read_text())
        self.assertEqual(data['status'], 'passed')
        self.assertEqual([r['profile'] for r in data['profiles']], ['selector', 'explicit'])
        pins = set()
        for row in data['profiles']:
            record = module_replay(row, base); pins.add(record['source_revision'])
            validate(record, source={'selector': 'selector', 'explicit': 'explicit-exits'}[row['profile']],
                     module_source=True)
            self.assertEqual(row['emitted_c_equal_bytes'], {c['label'].removesuffix('-export'): c['stdout_bytes']
                for c in record['commands'] if c['label'].endswith('-export')})
        self.assertEqual(len(pins), 1)

    def test_missing_context_public_api_or_substituted_route_rejects(self):
        data = json.loads((RESULTS / 'operation-lexical-modules.json').read_text())
        base = json.loads((ROOT / data['base_report']).read_text())
        for kind in ('context', 'public', 'route', 'contract'):
            record = deepcopy(module_replay(data['profiles'][0], base))
            if kind == 'context': del record['module_snapshot']['contexts']['source']
            elif kind == 'public': record['module_snapshot']['api']['functions']['finish'] = {}
            elif kind == 'route': record['route'] = 'isolated parsed lexical source; not public Surface source'
            else: record['contracts']['baseline']['cleanup'] = 'synthesized wait'
            with self.subTest(kind=kind), self.assertRaises((AssertionError, KeyError)):
                validate(record, source='selector', module_source=True)

    def test_four_public_receivers_keep_all_prior_observations(self):
        data = json.loads((RESULTS / 'operation-lexical-modules-public-regression.json').read_text())
        self.assertEqual(data['status'], 'passed')
        self.assertEqual([r['profile'] for r in data['profiles']], ['public', 'generation', 'forced', 'boundary'])
        for row in data['profiles']:
            name = row['profile']; run = json.loads((ROOT / row['base_report']).read_text())
            run.update(source_revision=data['source_and_tools'], core_tools_built_from=data['source_and_tools'])
            self.assertEqual(row['update_legacy_source'], name == 'public')
            if name == 'public':
                run['legacy']['source_revision'] = data['source_and_tools']; validate_source(run)
            elif name == 'boundary': boundary(run, frame_details=True, public_source=True)
            elif name == 'forced': forced(run, source=True, provider_scoped=True, public_source=True)
            else: settlement(run, planned=True, generation=True, source='generation',
                             provider_scoped=True, public_source=True)


if __name__ == '__main__':
    unittest.main()
