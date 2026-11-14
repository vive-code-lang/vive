"""Frozen late-information probes and bounded structural lookup construction."""
import builtins
import json
from pathlib import Path
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from surface.compiler import inference
from surface.compiler.model import Type
from surface.compiler.modules import load

HERE = Path(__file__).resolve().parents[1] / 'inference/indices'


def observe(case):
    original = inference.infer_outcome_inputs
    observations = []
    def invoke(checked):
        stats = dict(record_builds=0)
        def counted(*args, **kwargs):
            if args and isinstance(args[0], tuple) and args[0] and args[0][0][0] == 'left':
                stats['record_builds'] += 1
            return builtins.dict(*args, **kwargs)
        with patch.object(inference, 'dict', counted, create=True):
            original(checked)
        observations.append(stats)
    with patch.object(inference, 'infer_outcome_inputs', invoke):
        checked = load(HERE / case['source'])
    return checked, observations


class InferenceIndices(unittest.TestCase):
    def test_two_independent_contracts_build_one_record_table(self):
        cases = json.loads((HERE / 'CASES.json').read_text())['cases']
        self.assertEqual(len(cases), 2)
        for case in cases:
            with self.subTest(case=case['id']):
                checked, observations = observe(case)
                self.assertEqual(observations, [dict(record_builds=1)])
                for expected in case['inferred_private_inputs']:
                    actual = checked.functions[expected['function']].parameter_types[0].root().name
                    self.assertEqual(str(actual), expected['type'])

    def test_each_invocation_has_its_own_tables(self):
        case = json.loads((HERE / 'CASES.json').read_text())['cases'][0]
        for _ in range(2):
            _, observations = observe(case)
            self.assertEqual(observations, [dict(record_builds=1)])

    def test_annotated_fast_path_needs_no_structural_metadata(self):
        checked = SimpleNamespace(functions={'f': SimpleNamespace(parameter_types=[Type('Bool')])})
        inference.infer_outcome_inputs(checked)

    def test_unvisited_schema_metadata_stays_lazy(self):
        class Unvisited:
            def __iter__(self):
                raise AssertionError('unvisited host schemas were inspected')
        checked = SimpleNamespace(functions={'f': SimpleNamespace(parameter_types=[Type()], body=None)},
                                  host_schemas=Unvisited())
        inference.infer_outcome_inputs(checked)


if __name__ == '__main__':
    unittest.main()
