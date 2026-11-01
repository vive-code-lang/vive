"""Reject incomplete or altered actual declaration/diagnostic receipts."""
from importlib import import_module
import json
from pathlib import Path
import unittest

evidence = import_module('surface.tests.libraries.multi-output.admission.declaration_evidence')
REPORT = Path(__file__).resolve().parents[3] / 'docs/research/results/structured-word-calls/admission/declarations.json'


def read():
    return json.loads(REPORT.read_text())


class WordDeclarationEvidence(unittest.TestCase):
    def test_actual_queries_refusals_and_positive_forms_cover_the_frozen_contract(self):
        evidence.validate(read())

    def test_missing_queries_cases_emissions_or_normal_receipts_are_rejected(self):
        for section in ('commands', 'cases', 'emissions', 'normal'):
            data = read()
            (data['cases'][0]['normal'] if section == 'normal' else data[section]).pop()
            with self.subTest(section=section), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)

    def test_changed_diagnostic_or_false_publication_is_rejected(self):
        for defect in ('diagnostic', 'span', 'normal-file', 'internal-file', 'authority', 'exit'):
            data = read()
            row = data['cases'][3]
            if defect in ('diagnostic', 'span'):
                key = 'code' if defect == 'diagnostic' else 'column'
                row['internal']['diagnostic'][key] = 'S_OTHER' if key == 'code' else 99
                command = next(c for c in data['commands'] if c['label'] == row['id'] + '-internal-probe')
                command['stdout'] = json.dumps(row['internal'])
            elif defect == 'normal-file':
                row['normal'][0]['absent_outputs'] = []
            elif defect == 'internal-file':
                row['absent_internal_outputs'] = []
            elif defect == 'authority':
                data['normal_admission'] = True
            else:
                data['commands'][2]['exit_code'] = 2
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)

    def test_fabricated_query_flags_api_map_or_abi_is_rejected(self):
        for defect in ('generic', 'private', 'api', 'map', 'core'):
            data = read()
            if defect in ('generic', 'private'):
                name = 'key-generic' if defect == 'generic' else 'private-provider'
                row = next(r for r in data['cases'] if r['id'] == name)
                if defect == 'generic':
                    row['interface']['procedures'][0]['keyParams'] = []
                else:
                    row['interface']['procedures'] = data['cases'][0]['interface']['procedures']
                command = next(c for c in data['commands'] if c['label'] == name + '-declarations')
                command['stdout'] = json.dumps(row['interface'])
            elif defect == 'core':
                data['emissions'][1]['core'] = data['emissions'][1]['core'].replace('v1?:word', 'v1:word')
            else:
                emission = data['emissions'][1]
                reply = emission['reply']
                if defect == 'api':
                    reply['api']['sums']['Answer'][0][1] = []
                else:
                    reply['mappings'][0]['core_line'] = 10000
                command = next(c for c in data['commands'] if c['label'] == 'separate-outputs-ordinary-shared-emit')
                command['stdout'] = json.dumps(reply)
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)


if __name__ == '__main__':
    unittest.main()
