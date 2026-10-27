"""Corrupted evidence must not pass because totals and pass flags still match."""
import copy
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/'scripts'))
from spec_evidence import check_parameter_evidence


class ParameterEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.evidence = json.loads((ROOT/'docs/spec/results/surface-parameters.json').read_text())
        cls.cases = json.loads((ROOT/'surface/tests/parameters/cases.json').read_text())['cases']
        cls.owners = json.loads((ROOT/'surface/tests/resources/exit-policy.json').read_text())['cases']

    def check(self, evidence):
        check_parameter_evidence(evidence, self.cases, self.owners)

    def test_retained_record_and_semantically_irrelevant_row_order(self):
        self.check(self.evidence)
        changed = copy.deepcopy(self.evidence)
        changed['runs']['parameters-clang']['runs'].reverse()
        changed['runs']['parameters-owned-clang']['reference'].reverse()
        for rows in changed['runs']['parameters-owned-clang']['native'].values():
            rows.reverse()
        self.check(changed)

    def test_mislabeled_parameter_rows_preserve_totals_but_reject(self):
        for field, value in [('entry', 'missing'), ('strategy', 'other')]:
            with self.subTest(field=field):
                changed = copy.deepcopy(self.evidence)
                changed['runs']['parameters-clang']['runs'][0][field] = value
                with self.assertRaises(AssertionError): self.check(changed)
        for mode in ('duplicate', 'rebalance-counts'):
            with self.subTest(mode=mode):
                changed = copy.deepcopy(self.evidence)
                rows = changed['runs']['parameters-clang']['runs']
                if mode == 'duplicate':
                    rows[-1]['strategy'], rows[-1]['entry'] = rows[0]['strategy'], rows[0]['entry']
                else:
                    rows[0]['cases'] -= 1; rows[1]['cases'] += 1
                with self.assertRaises(AssertionError): self.check(changed)

    def test_owner_reference_ids_inputs_payloads_and_strategies(self):
        for mode in ('id', 'strategy', 'inputs', 'words', 'fault', 'duplicate'):
            with self.subTest(mode=mode):
                changed = copy.deepcopy(self.evidence)
                rows = changed['runs']['parameters-owned-gcc']['reference']
                if mode == 'id': rows[0]['id'] = 'missing'
                elif mode == 'strategy': rows[0]['strategy'] = 'other'
                elif mode == 'inputs': rows[0]['observed']['inputs'][1] += 1
                elif mode == 'words': rows[0]['observed']['words'][1] += 1
                elif mode == 'fault': rows[0]['observed']['fault'] = 'unexpected'
                else: rows[-1] = copy.deepcopy(rows[0])
                with self.assertRaises(AssertionError): self.check(changed)

    def test_native_labels_and_post_merge_records_are_checked(self):
        changed = copy.deepcopy(self.evidence)
        native = changed['runs']['parameters-owned-clang']['native']
        rows = native.pop('inline-O0'); native['inline-other'] = rows
        with self.assertRaises(AssertionError): self.check(changed)
        changed = copy.deepcopy(self.evidence)
        changed['post_merge_replay']['runs']['parameters-current-owned']['reference'][0]['observed']['ok'] = False
        with self.assertRaises(AssertionError): self.check(changed)


if __name__ == '__main__': unittest.main()
