"""Wrong policies must be admitted and disagree with the independent receiver."""
from copy import deepcopy
import json
from pathlib import Path
import unittest
import subprocess
import sys

from surface.tests.operations.split.evidence import expand_literal, validate, validate_forwarding

ROOT = Path(__file__).resolve().parents[2]


class SplitEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads((ROOT/'docs/spec/results/surface-operation-split-runtime.json').read_text())

    def test_literal_outputs_and_mutant_disagreement_sets(self):
        validate(self.record)

    def test_optimized_python_cannot_turn_missing_evidence_into_a_pass(self):
        command = [sys.executable, '-O', '-c',
            "from surface.tests.operations.split.evidence import validate; validate({'status':'not-run'})"]
        result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('evidence validation requires Python assertions', result.stderr)

    def test_concise_core_control_keeps_the_same_independent_oracle(self):
        record = json.loads((ROOT/'docs/spec/results/surface-operation-split-compact.json').read_text())
        validate(record, compact=True)
        for mode in ({}, {'planned': True}, {'surface': True}):
            with self.subTest(mode=mode), self.assertRaises(AssertionError):
                validate(record, **mode)

    def test_literal_receiver_retains_the_complete_matching_receipts(self):
        base = json.loads((ROOT/'docs/spec/results/surface-operation-split-compact.json').read_text())
        record = json.loads((ROOT/'docs/spec/results/surface-operation-split-literal.json').read_text())
        expanded = expand_literal(base, record)
        self.assertEqual(expanded['commands'], base['commands'])
        self.assertEqual(expanded['observations'], base['observations'])
        self.assertNotEqual(expanded['source_revision'], base['source_revision'])
        broken = deepcopy(base)
        broken['commands'].pop()
        with self.assertRaises((AssertionError, KeyError)): expand_literal(broken, record)

    def test_actual_surface_receiver_cannot_be_replaced_by_an_internal_plan(self):
        record = json.loads((ROOT/'docs/spec/results/surface-operation-forwarding-runtime.json').read_text())
        validate(record, surface=True)
        with self.assertRaises(AssertionError): validate(record, planned=True)
        for mutation in ('missing-source', 'wrong-tool', 'private-query'):
            changed = deepcopy(record)
            receipt = next(r for r in changed['commands'] if r['label'] == 'baseline-surface')
            if mutation == 'missing-source': changed['commands'].remove(receipt)
            elif mutation == 'wrong-tool': receipt['argv'][0] = 'echo'
            else: receipt['argv'].append('--within')
            with self.subTest(mutation=mutation), self.assertRaises((AssertionError, KeyError)):
                validate(changed, surface=True)

    def test_source_admission_and_each_retained_input_remain_independent(self):
        record = json.loads((ROOT/'docs/spec/results/surface-operation-forwarding-source.json').read_text())
        validate_forwarding(record)
        for mutation in ('changed-diagnostic', 'overwritten-input', 'visible-private-api', 'missing-writeback'):
            changed = deepcopy(record)
            receipts = {r['label']:r for r in changed['commands']}
            if mutation == 'changed-diagnostic':
                receipts['bound-duty-source']['stderr'] = '{"diagnostic":{"code":"S_SYNTAX"}}'
            elif mutation == 'overwritten-input':
                receipts['different-root']['argv'] = receipts['exact-root-positive']['argv']
            elif mutation == 'visible-private-api':
                receipts['split-zero-api']['stdout'] = '{"functions":{"finish":{}}}'
            else: changed['commands'].remove(receipts['writeback-core'])
            with self.subTest(mutation=mutation), self.assertRaises((AssertionError, KeyError)):
                validate_forwarding(changed)

    def test_generated_plan_is_distinct_and_preserves_public_query_exits(self):
        record = json.loads((ROOT/'docs/spec/results/surface-operation-split-planned.json').read_text())
        validate(record, planned=True)
        with self.assertRaises(AssertionError): validate(record)
        for mutation in ('missing-query', 'changed-refusal', 'private-query'):
            changed = deepcopy(record)
            query = next(r for r in changed['commands'] if r['label'] == 'provider-query')
            if mutation == 'missing-query': changed['commands'].remove(query)
            elif mutation == 'private-query': query['argv'].append('--within')
            else:
                interface = json.loads(query['stdout'])
                proc = next(p for p in interface['procedures'] if p['name'] == 'target_first')
                next(f for f in proc['formals'] if f['name'] == 'both')['err'] = False
                query['stdout'] = json.dumps(interface)
            with self.subTest(mutation=mutation), self.assertRaises((AssertionError, KeyError)):
                validate(changed, planned=True)

    def test_refusal_custody_and_wrong_policy_evidence_cannot_disappear(self):
        for mutation in ('missing-denial', 'false-reference', 'mutant-rejected', 'weak-sanitizer', 'dirty-source'):
            record = deepcopy(self.record)
            if mutation == 'missing-denial':
                record['commands'] = [r for r in record['commands'] if r['label'] != 'baseline-gcc_O2-7-1-1']
            elif mutation == 'false-reference':
                record['observations']['accept-stale-ack-reference'] = deepcopy(record['observations']['baseline-reference'])
            elif mutation == 'mutant-rejected':
                next(r for r in record['commands'] if r['label']=='wrong-local-value-check')['exit_code']=1
            elif mutation == 'weak-sanitizer':
                next(r for r in record['commands'] if r['label']=='baseline-sanitized-cc')['argv'].remove('-fno-sanitize-recover=all')
            else:
                record['working_changes'] = [' M surface/tests/operations/split/driver.vive.inc']
            with self.subTest(mutation=mutation), self.assertRaises((AssertionError, KeyError)):
                validate(record)


if __name__ == '__main__':
    unittest.main()
