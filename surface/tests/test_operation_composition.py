"""A released buffer does not discharge the separate late acknowledgement duty."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.operations.composition.evidence import validate_source
from surface.tests.operations.split.evidence import validate

RESULTS = Path(__file__).resolve().parents[2]/'docs/spec/results'


class OperationComposition(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = json.loads((RESULTS/'surface-operation-composition-source.json').read_text())
        cls.runtime = json.loads((RESULTS/'surface-operation-composition-runtime.json').read_text())

    def test_source_custody_and_locations(self):
        validate_source(self.source)
        for mutation in ('missing-positive', 'wrong-location', 'wrong-reason', 'overwritten-input'):
            changed = deepcopy(self.source)
            row = changed['checks'][0]
            if mutation == 'missing-positive': del row['positive']
            elif mutation == 'wrong-location':
                row['negative']['stderr'] = row['negative']['stderr'].replace(':10:', ':11:')
            elif mutation == 'wrong-reason': row['negative']['stderr'] = 'parse error'
            else: row['negative']['argv'] = row['positive']['argv']
            with self.subTest(mutation=mutation), self.assertRaises((AssertionError, KeyError)):
                validate_source(changed)

    def test_runtime_keeps_the_independent_oracle_and_remains_core_only(self):
        validate(self.runtime, composition=True)
        for profile in ({}, {'surface': True}, {'planned': True}, {'literal': True}):
            with self.subTest(profile=profile), self.assertRaises(AssertionError):
                validate(self.runtime, **profile)

    def test_missing_release_or_wrong_buffer_content_cannot_qualify(self):
        for field in ('releases', 'final_word'):
            changed = deepcopy(self.runtime)
            row = changed['observations']['baseline-clang_O0'][0]
            row['observed'][field] = 0
            label = 'baseline-clang_O0-'+row['case']+'-'+str(row['denied'])
            receipt = next(c for c in changed['commands'] if c['label'] == label)
            receipt['stdout'] = json.dumps(row['observed'])+'\n'
            with self.subTest(field=field), self.assertRaises(AssertionError):
                validate(changed, composition=True)


if __name__ == '__main__':
    unittest.main()
