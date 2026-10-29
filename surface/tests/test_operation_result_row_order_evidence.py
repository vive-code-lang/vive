"""Independent positional observers test row permutations and both outcomes."""
from copy import deepcopy
import json
from pathlib import Path
import unittest
from surface.tests.operations.settlement.nested.source.ordering.evidence import validate as ordering

RESULTS=Path(__file__).resolve().parents[2]/'docs/spec/results'
def read(name):return json.loads((RESULTS/name).read_text())

class OperationResultRowOrderEvidence(unittest.TestCase):
    def test_native_permutations_and_semantic_rename_match_the_frozen_contract(self):
        ordering(read('surface-result-row-order.json'),candidate='row')

    def test_distinct_values_catch_transposition_on_each_nested_outcome(self):
        original=read('surface-result-row-branches.json');ordering(original,candidate='row-branches')
        for variant in ('permuted','child-permuted','child-refused','refused'):
            record=deepcopy(original);key=variant+'-clang_O2';value=record['observations'][key]
            value['words'].reverse()
            next(c for c in record['commands'] if c['label']==key)['stdout']=json.dumps(value)+'\n'
            with self.subTest(variant=variant),self.assertRaises(AssertionError):ordering(record,candidate='row-branches')
        record=deepcopy(original)
        record['commands']=[c for c in record['commands'] if not c['label'].startswith('wrong-child-values')]
        with self.assertRaises((AssertionError,KeyError)):ordering(record,candidate='row-branches')

if __name__=='__main__':unittest.main()
