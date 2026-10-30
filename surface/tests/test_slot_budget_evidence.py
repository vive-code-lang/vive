"""Missing or corrupted budget receipts cannot become optimization qualification."""
import json
import importlib
from pathlib import Path
import unittest

from slot_budget_evidence import validate, validate_peer

REPORTS = Path(__file__).resolve().parents[2] / 'docs/research/results/output-slot-budget'


def read(name):
    return json.loads((REPORTS / (name + '.json')).read_text())


class SlotBudgetEvidence(unittest.TestCase):
    def test_peer_budget_and_older_owner_histories(self):
        validate_peer(read('peer'))

    def test_peer_missing_cleanup_and_modified_sentinels_fail(self):
        for defect in ('cleanup', 'sentinel', 'missing', 'budget'):
            data = read('peer'); rows = {r['label']:r for r in data['commands']}
            if defect == 'cleanup':
                row = rows['discarded-inline-temporary-reference']
                row['stdout'] = row['stdout'].replace(',C11', '', 1)
            elif defect == 'sentinel':
                row = rows['discarded-shared-lazy-O2-run']
                row['stdout'] = row['stdout'].replace('0 111 222', '0 111 0', 1)
            elif defect == 'missing': data['commands'].pop()
            else:
                next(r for r in data['emissions'] if r['case'] == 'retained-15')['locals'] += 1
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                validate_peer(data)

    def test_repaired_full_scalar_and_resource_receipts(self):
        scalar = importlib.import_module('surface.tests.temporary-words.evidence')
        resources = importlib.import_module('surface.tests.resources.failure-scope.evidence')
        for name in ('loops', 'consumed-ok', 'consumed-err', 'consumed-both', 'singletons'):
            scalar.validate_scalar(read('repaired-' + name))
        for name in ('resources', 'neighbors'):
            resources.validate_temporary(read('repaired-' + name))
        scalar.validate_owners(read('repaired-owners'))
        scalar.validate_mutations(read('repaired-mutations'))

    def test_retained_boundaries_and_behavior(self):
        validate(read('regression'), expectation='regression')
        validate(read('fixed'), expectation='fixed')
        validate(read('lazy'), expectation='fixed', lazy=True)

    def test_missing_or_duplicate_receipts_fail(self):
        for kind in ('command', 'emission', 'duplicate'):
            data = read('fixed')
            if kind == 'command': data['commands'].pop()
            elif kind == 'emission': data['emissions'].pop()
            else: data['commands'].append(data['commands'][0])
            with self.subTest(kind=kind), self.assertRaises((AssertionError, KeyError)):
                validate(data, expectation='fixed')

    def test_regression_or_mode_relabeling_fails(self):
        with self.assertRaises(AssertionError): validate(read('regression'), expectation='fixed')
        with self.assertRaises(AssertionError): validate(read('lazy'), expectation='fixed')
        data = read('fixed')
        data['emissions'][1]['locals'] += 1
        with self.assertRaises(AssertionError): validate(data, expectation='fixed')

    def test_bad_ignored_output_and_sanitizer_bypass_fail(self):
        for defect in ('reference', 'native', 'sanitizer', 'provider'):
            data = read('fixed')
            rows = {r['label']: r for r in data['commands']}
            label = 'provider-32-inline-temporary'
            if defect == 'reference':
                rows[label + '-reference-5']['stdout'] = '{"status":"ok","result":0}\n'
            elif defect == 'native':
                row = rows[label + '-O2-run']
                values = [json.loads(s) for s in row['stdout'].splitlines()]
                values[-2]['words'] = [0]
                row['stdout'] = '\n'.join(map(json.dumps, values))
            elif defect == 'sanitizer':
                rows[label + '-sanitized-build']['argv'].remove('-fno-sanitize-recover=all')
            else:
                row = rows['consumed-declarations']; interface = json.loads(row['stdout'])
                interface['procedures'][0]['formals'][0]['err'] = True
                row['stdout'] = json.dumps(interface)
            with self.subTest(defect=defect), self.assertRaises(AssertionError):
                validate(data, expectation='fixed')
