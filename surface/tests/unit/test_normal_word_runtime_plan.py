"""Protect normal-path replay coverage and the retained finite source limits."""
from importlib import import_module
import json
from pathlib import Path
import unittest

inputs = import_module('surface.tests.libraries.multi-output.admission.normal_runtime_inputs')
HERE = Path(__file__).resolve().parents[1] / 'libraries/multi-output'


class NormalWordRuntimePlan(unittest.TestCase):
    def test_all_original_controls_and_normal_consumers_have_fixed_dimensions(self):
        families = inputs.families()
        self.assertEqual(inputs.dimensions(families), dict(families=176, artifacts=916, reference=13696, native=41088))
        self.assertEqual({p: sum(f['profile'] == p for f in families) for p in
            ('arities', 'edge-values', 'arguments', 'faults', 'candidate', 'legacy', 'singletons')},
            {'arities': 50, 'edge-values': 70, 'arguments': 30, 'faults': 16, 'candidate': 8, 'legacy': 1, 'singletons': 1})
        self.assertEqual(len({f['id'] for f in families}), 176)

    def test_bounded_profile_keeps_original_literals_and_deferral_separate(self):
        paths = [HERE / 'edge-values/cases.json', HERE / 'edge-values/bounded32.json']
        original_bytes = [p.read_bytes() for p in paths]
        families = inputs.families()
        bounded = [f for f in families if f['profile'] == 'edge-values']
        self.assertEqual(sum(len(f['cases']) for f in bounded), 2660)
        self.assertTrue(any(c['id'].startswith('run-u32-') for f in bounded for c in f['cases']))
        self.assertTrue(all('domain Word=0..4294967295;' in f['source'] for f in bounded))
        self.assertEqual(json.loads(paths[1].read_text())['deferred_original_literals'], 576)
        self.assertEqual([p.read_bytes() for p in paths], original_bytes)


if __name__ == '__main__':
    unittest.main()
