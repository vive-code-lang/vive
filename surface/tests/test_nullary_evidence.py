import copy
import importlib.util
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[2]
HERE = ROOT / 'surface/tests/public-outcomes/nullary'


def load(name):
    spec = importlib.util.spec_from_file_location('nullary_' + name, HERE / (name + '.py'))
    module = importlib.util.module_from_spec(spec); spec.loader.exec_module(module)
    return module


class NullaryEvidence(unittest.TestCase):
    def setUp(self):
        self.records = load('retain').expand(json.loads((ROOT / 'docs/spec/results/surface-nullary-inputs.json').read_text()))

    def test_complete_independent_observations(self):
        load('evidence').validate(self.records)

    def test_missing_or_corrupted_observations_refuse(self):
        def lost_case(r): r['bounds']['gcc']['groups']['inline']['reference'].pop()
        def lost_effect(r): r['physical']['after']['groups']['run-inline']['delayed']['first']['detected_by']['/usr/sbin/gcc']['observations'][0]['events'] = []
        def lost_tag(r): r['bounds']['clang']['controls'][0]['detected'] = False
        def sanitizer(r): next(c for c in r['physical']['after']['commands'] if c['label']=='run-inline-gcc-san-valid-zero')['stderr_bytes'] = 1
        for mutate in (lost_case, lost_effect, lost_tag, sanitizer):
            record = copy.deepcopy(self.records); mutate(record)
            with self.subTest(mutation=mutate.__name__), self.assertRaises((AssertionError, ValueError)):
                load('evidence').validate(record)
