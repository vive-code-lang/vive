"""Independence and finite-scope controls for the resource reference model."""
import copy
import importlib.util
import json
from pathlib import Path
import unittest

HERE = Path(__file__).resolve().parents[1] / 'resources'
spec = importlib.util.spec_from_file_location('resource_model', HERE/'model.py')
model = importlib.util.module_from_spec(spec)
spec.loader.exec_module(model)


class ResourceModel(unittest.TestCase):
    def test_expected_results_cannot_teach_the_model(self):
        corpus = json.loads((HERE/'cases.json').read_text())
        for case in corpus['cases']:
            changed = copy.deepcopy(case)
            changed['expected'] = {'status':'made-up', 'value':999, 'events':['invented']}
            self.assertEqual(model.source(corpus['file_bytes'], case), model.source(corpus['file_bytes'], changed))

    def test_ambiguous_acquisition_script_is_not_silently_accepted(self):
        with self.assertRaisesRegex(ValueError, 'distinct acquisition offsets'):
            model.source([11,23], {'inputs':[0,1,0,1], 'controls':{}})

if __name__ == '__main__':
    unittest.main()
