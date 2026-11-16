"""Check inferred private contracts across two independently specified call graphs."""
import json
from pathlib import Path
import unittest

from surface.tests.native import check, load
from surface.tests.structured_support import type_name


HERE = Path(__file__).resolve().parents[1] / 'inference/indices'


class InferenceIndices(unittest.TestCase):
    def test_inference_reaches_every_caller_in_the_chain_and_diamond(self):
        for case in json.loads((HERE / 'CASES.json').read_text())['cases']:
            with self.subTest(case=case['id']):
                program = load(HERE / case['source'])
                for expected in case['inferred_private_inputs']:
                    parameters = dict(program.functions[expected['function']]['parameters'])
                    self.assertEqual(type_name(parameters[expected['parameter']]), expected['type'])
                self.assertEqual(program.api(case['entry'])['functions'][case['entry']]['result'], 'N')

    def test_independent_invocations_do_not_share_a_record_or_domain(self):
        source = (HERE / 'chain.vive').read_text()
        for name in ('Pair', 'Window', 'Pair'):
            program = check(source.replace('Pair', name))
            self.assertEqual(program.functions['first']['parameters'],
                             [['value', {'Result': [name, 'Code']}]])
            self.assertEqual(set(program.observation['records']), {name})

    def test_scalar_inference_and_explicit_signatures_need_no_provider(self):
        for parameter in ('x:Bool', 'x'):
            source = f'module truth; identity({parameter})->Bool {{ return x; }} pub run(y:Bool)->Bool {{ return identity(y); }}'
            program = check(source)
            self.assertEqual(program.functions['identity']['parameters'], [['x', 'Bool']])
            self.assertFalse(program.observation['providers'])


if __name__ == '__main__':
    unittest.main()
