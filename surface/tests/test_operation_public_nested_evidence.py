"""Public admission evidence cannot substitute internal emission or drop paths."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.operations.settlement.evidence import validate as settlement
from surface.tests.operations.settlement.nested.continuations import validate as forced
from surface.tests.operations.settlement.nested.source.evidence import validate_edits
from surface.tests.operations.settlement.nested.source.ordering.evidence import validate as ordering
from surface.tests.operations.settlement.nested.source.integration.public_evidence import validate_source
from surface.tests.operations.split.evidence import validate as split

ROOT = Path(__file__).resolve().parents[2]
EVIDENCE = ROOT / 'docs/spec/results/nested-public'


class PublicNestedEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.records = {p.stem: json.loads(p.read_text()) for p in EVIDENCE.glob('*.json')}

    def test_actual_normal_tools_and_independent_native_receivers(self):
        self.assertEqual(set(self.records), {'tools', 'inferred', 'explicit', 'generation',
            'ambient', 'ambient-refusal', 'forced', 'ordering', 'edits', 'split', 'split-refusal'})
        revisions = {r['source_revision'] for r in self.records.values()}
        self.assertEqual(len(revisions), 1)
        validate_source(self.records['tools'])
        for name in ('inferred', 'explicit', 'generation', 'ambient', 'ambient-refusal'):
            with self.subTest(name=name):
                settlement(self.records[name], planned=True, source=name.split('-')[0],
                    generation=name == 'generation', ambient=name.startswith('ambient'),
                    ambient_refusal=name == 'ambient-refusal', provider_scoped=True, public_source=True)
        forced(self.records['forced'], source=True, provider_scoped=True, public_source=True)
        ordering(self.records['ordering'], candidate='scoped-branches', public_source=True)
        validate_edits(self.records['edits'], provider_scoped=True, public_source=True)
        split(self.records['split'], nested_source='helper', public_source=True)
        split(self.records['split-refusal'], nested_source='helper-refusal', public_source=True)

    def test_consistently_corrupted_public_context_is_not_an_oracle(self):
        for kind in ('anchor', 'duty', 'field-order', 'false-core-admission'):
            changed = deepcopy(self.records['tools'])
            case = changed['cases'][0]
            if kind == 'anchor': case['contract']['roles'][1]['anchor'] = 'other'
            elif kind == 'duty': case['contract']['ordinary_exits']['err'].remove('late')
            elif kind == 'field-order': case['contract']['result_fields'] = []
            for row in changed['commands']:
                if row['label'].startswith('inferred-context-'):
                    reply = json.loads(row['stdout'])
                    reply.get('functions', reply.get('operation_contracts'))['finish'] = case['contract']
                    if kind == 'false-core-admission': reply['boundaries']['core_admission'] = 'passed'
                    row['stdout'] = json.dumps(reply)
            with self.subTest(kind=kind), self.assertRaises(AssertionError): validate_source(changed)

    def test_internal_substitution_and_missing_legacy_receipt_reject(self):
        for kind in ('internal', 'missing-receipt', 'missing-legacy'):
            changed = deepcopy(self.records['tools'])
            if kind == 'internal': changed['route'] = 'modules.load(experimental_nested=True)'
            elif kind == 'missing-receipt': changed['commands'].pop()
            else: changed['legacy']['commands'].pop()
            with self.subTest(kind=kind), self.assertRaises((AssertionError, KeyError)):
                validate_source(changed)


if __name__ == '__main__':
    unittest.main()
