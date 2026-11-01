"""Freeze Source boundary expectations independently of its actual probe."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

CORPUS = Path(__file__).resolve().parents[1] / 'libraries/multi-output/admission/declarations.json'
POSITIVES = {'separate-outputs', 'shared-output', 'empty-alternatives'}
REFUSALS = {'wrong-input-name', 'missing-input', 'extra-input', 'extra-success-output',
            'missing-success-output', 'missing-error-output', 'unused-vacant',
            'nominal-input', 'resource-input', 'byte-view-input', 'generic',
            'key-generic', 'order-generic', 'private-provider', 'missing-procedure',
            'reserved-export', 'public-source-prototype', 'inferred-source-prototype',
            'wrong-alternative', 'extra-alternative', 'outcome-input'}


def validate(data):
    assert data['status'] == 'frozen-before-declaration-receiver-implementation'
    assert data['admission'] == 'normal-closed'
    rows = {r['id']: r for r in data['cases']}
    assert len(rows) == len(data['cases']) == 24 and set(rows) == POSITIVES | REFUSALS
    for name, row in rows.items():
        code = ('S_SIGNATURE' if name == 'inferred-source-prototype' else
                'S_UNSUPPORTED' if name == 'outcome-input' else 'S_LIBRARY')
        assert row['core_expected'] == 'accepted'
        assert row['internal_expected'] == ('accepted' if name in POSITIVES else code)
        assert row['normal_expected'] == code
        assert row['provider'].startswith('import storage\n')
        assert row['source'].startswith('module word_declaration_candidate;')
    assert rows['generic']['query_expectations'] == dict(params=['T'], keyParams=[], orderParams=[])
    assert rows['key-generic']['query_expectations'] == dict(params=['K'], keyParams=['K'], orderParams=[])
    assert rows['order-generic']['query_expectations'] == dict(params=['K'], keyParams=[], orderParams=['K'])
    assert rows['private-provider']['query_expectations'] == dict(exported=False)
    assert (data['planned_core_admissions'], data['planned_internal_acceptances'],
            data['planned_internal_refusals'], data['planned_normal_cli_refusals']) == (24, 3, 21, 72)


class WordDeclarationOracle(unittest.TestCase):
    def test_frozen_contract_covers_valid_internal_shapes_and_narrower_refusals(self):
        validate(json.loads(CORPUS.read_text()))

    def test_witnesses_preserve_resource_visibility_and_empty_payload_distinctions(self):
        rows = {r['id']: r for r in json.loads(CORPUS.read_text())['cases']}
        self.assertIn('resource Ticket value:word', rows['resource-input']['provider'])
        self.assertIn('deliver in n:Ticket', rows['resource-input']['provider'])
        self.assertIn('private proc deliver', rows['private-provider']['provider'])
        self.assertIn('sum Answer { Err, Ok }', rows['empty-alternatives']['source'])
        self.assertIn('deliver(other:N)', rows['wrong-input-name']['source'])
        self.assertIn('ghost?:word', rows['unused-vacant']['provider'])

    def test_missing_neighbors_changed_authority_and_weakened_diagnostics_are_rejected(self):
        original = json.loads(CORPUS.read_text())
        for defect in ('case', 'generic', 'normal', 'early-diagnostic'):
            data = deepcopy(original)
            if defect == 'case':
                data['cases'].pop()
            else:
                name = 'key-generic' if defect == 'generic' else 'outcome-input'
                row = next(r for r in data['cases'] if r['id'] == name)
                if defect == 'generic':
                    row['query_expectations']['params'] = []
                elif defect == 'normal':
                    row['normal_expected'] = 'accepted'
                else:
                    row['internal_expected'] = 'S_LIBRARY'
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                validate(data)


if __name__ == '__main__':
    unittest.main()
