"""Reject ambiguous or malformed scalar observations before oracle comparison."""
from importlib import import_module
import json
import unittest

receiver = import_module('surface.tests.pattern-bindings.replay')


class PatternBindingReceiver(unittest.TestCase):
    def test_return_and_trap_are_distinct_and_exact(self):
        for ok, words in [(True, [0]), (True, [2**64-1]), (False, [])]:
            row = dict(inputs=[0]*8, ok=ok, words=words, fault=None)
            self.assertEqual(receiver.observations(json.dumps(row)), [row])

    def test_python_boolean_integer_equality_cannot_hide_bad_types(self):
        baseline = dict(inputs=[0]*8, ok=True, words=[1], fault=None)
        for key, bad in [('ok', 1), ('ok', 0), ('words', [True]), ('words', [1.0]),
                         ('inputs', [False]*8), ('inputs', [0.0]*8)]:
            with self.subTest(key=key, bad=bad):
                row = {**baseline, key:bad}
                with self.assertRaises(ValueError): receiver.validate_observation(row)

    def test_unpublished_values_bad_arity_and_unknown_fields_refuse(self):
        baseline = dict(inputs=[0]*8, ok=True, words=[1], fault=None)
        variants = [{**baseline, 'ok':False}, {**baseline, 'words':[]},
                    {**baseline, 'words':[1,2]}, {**baseline, 'words':[-1]},
                    {**baseline, 'words':[2**64]}, {**baseline, 'inputs':[0]*7},
                    {**baseline, 'inputs':[0]*9}, {**baseline, 'fault':'panic'},
                    {**baseline, 'extra':None}]
        for row in variants:
            with self.subTest(row=row), self.assertRaises(ValueError):
                receiver.validate_observation(row)

    def test_duplicate_fields_and_non_json_cannot_be_accepted(self):
        raw = '{"inputs":[0,0,0,0,0,0,0,0],"ok":false,"ok":true,"words":[1],"fault":null}'
        for text in [raw, 'not json', '[]']:
            with self.subTest(text=text), self.assertRaises(ValueError):
                receiver.observations(text)


if __name__ == '__main__': unittest.main()
