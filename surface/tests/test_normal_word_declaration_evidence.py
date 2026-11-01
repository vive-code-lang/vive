"""Keep normal declaration admission separate from the retained closed baseline."""
from copy import deepcopy
from importlib import import_module
import json
from pathlib import Path
import unittest

evidence = import_module('surface.tests.libraries.multi-output.admission.normal_declaration_evidence')
REPORT = Path(__file__).resolve().parents[2] / 'docs/research/results/structured-word-calls/admission/normal-declarations.json'


class NormalWordDeclarationEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = json.loads(REPORT.read_text())

    def test_actual_normal_positive_and_refused_neighbors(self):
        evidence.validate(deepcopy(self.original))

    def test_missing_queries_routes_or_emissions_are_rejected(self):
        for defect in ('commands', 'cases', 'artifacts', 'route'):
            data = deepcopy(self.original)
            if defect == 'route':
                data['cases'][0]['routes'].pop()
            else:
                data[defect].pop()
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)

    def test_relabelled_refusal_or_partial_publication_is_rejected(self):
        for defect in ('diagnostic', 'output', 'singleton', 'source'):
            data = deepcopy(self.original)
            if defect == 'singleton':
                next(r for r in data['cases'] if r['id'].startswith('singleton-'))['output_publications'] = 1
            elif defect == 'source':
                data['cases'][0]['source'] += '\n// changed\n'
            else:
                case = next(r for r in data['cases'] if r['id'] == 'wrong-input-name')
                row = case['routes'][0]
                if defect == 'output':
                    row['outputs_present'] = True
                else:
                    row['reply']['diagnostic']['code'] = 'S_OTHER'
                    next(c for c in data['commands'] if c['label'] == case['id'] + '-check')['stderr'] = json.dumps(row['reply'])
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)


if __name__ == '__main__':
    unittest.main()
