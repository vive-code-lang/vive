"""Manual preimplementation pairs and semantic/malformed corruption controls."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tools.custody_format import COMPACT, EXPANDED, FormatUnavailable, decode, encode

PACKET = Path(__file__).resolve().parents[1] / 'context/custody-format/examples.json'


def wire(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False)


class CustodyFormat(unittest.TestCase):
    def setUp(self):
        packet = json.loads(PACKET.read_text())
        self.examples = {example['id']: example for example in packet['examples']}
        self.assertEqual(list(self.examples), ['A04', 'A09', 'A11', 'A01'])

    def exact(self, actual, expected):
        self.assertEqual(wire(actual), wire(expected))

    def test_manual_pairs_in_both_directions(self):
        for name, row in self.examples.items():
            with self.subTest(example=name):
                self.exact(decode(row['compact']), row['expected_full'])
                self.exact(encode(row['expected_full']), row['compact'])
                self.exact(decode(encode(row['expected_full'], style='expanded')), row['expected_full'])

    def test_valid_semantic_corruption_is_not_certified_by_the_codec(self):
        # A format decoder must preserve offered values, not invent type admission.
        for name, change in [
            ('A04', lambda c: c['v'].__setitem__('live', [1])),
            ('A09', lambda c: c['v'].__setitem__('loop', None)),
            ('A11', lambda c: c['v']['trap_duty'].__setitem__(0, [0, 'close_reader', 'owning-caller'])),
            ('A04', lambda c: c['v']['domains'].pop('Count'))]:
            with self.subTest(example=name, change=change):
                damaged = deepcopy(self.examples[name]['compact']); change(damaged)
                self.assertNotEqual(wire(decode(damaged)), wire(self.examples[name]['expected_full']))

    def test_malformed_and_conflicting_references_refuse(self):
        for change in [
            lambda c: c['v'].__setitem__('live', [2]),
            lambda c: c['v'].__setitem__('live', [True]),
            lambda c: c['v'].__setitem__('live', [-1]),
            lambda c: c['f'].__setitem__(1, True),
            lambda c: c['v']['site'].__setitem__(1, [22, 19, 22, 11]),
            lambda c: c['b'].append(deepcopy(c['b'][0])),
            lambda c: c['b'][1].__setitem__(0, c['b'][0][0]),
            lambda c: c.__setitem__('unknown', True),
            lambda c: c['v'].__setitem__('unknown', True)]:
            damaged = deepcopy(self.examples['A04']['compact']); change(damaged)
            with self.subTest(change=change), self.assertRaises(FormatUnavailable): decode(damaged)

    def test_unknown_or_mixed_records_keep_expanded_fallback(self):
        for change in [
            lambda f: f.__setitem__('future', {'not_omitted': [True, 1, None]}),
            lambda f: f['site'].__setitem__('future', 'kept'),
            lambda f: f['bindings'][0].__setitem__('future', 'kept'),
            lambda f: f.__setitem__('name_resolution', []),
            lambda f: f.__setitem__('live', None),
            lambda f: f['bindings'][0]['function'].__setitem__('file', '/oracle/other.vive')]:
            full = deepcopy(self.examples['A04']['expected_full']); change(full)
            encoded = encode(full)
            self.assertEqual(encoded['format'], EXPANDED)
            self.exact(decode(encoded), full)

    def test_copies_preserve_input_and_separate_reference_occurrences(self):
        full = deepcopy(self.examples['A11']['expected_full']); original = deepcopy(full)
        compact = encode(full); self.exact(full, original)
        full['live'][0]['function']['name_span'][0] = 999
        self.exact(compact, self.examples['A11']['compact'])
        expanded = decode(compact)
        compact['f'][2][0] = 999
        self.exact(expanded, original)
        expanded['live'][0]['function']['name_span'][0] = 888
        self.assertNotEqual(expanded['bindings'][0]['function']['name_span'][0], 888)
        self.assertNotEqual(expanded['trap_duty'][0]['owner']['function']['name_span'][0], 888)

    def test_explicit_budgets_and_integer_JSON_profile(self):
        cycle = []; cycle.append(cycle)
        for value in ({'cycle': cycle}, {'float': 1.0}, {'float': float('nan')},
                      {'huge': 1 << 4096}, {'text': 'x' * 16385}, {'nodes': [0] * 8192},
                      {'tuple': ()}, {'key': {1: 'not-a-string'}}):
            with self.subTest(value_type=type(value)), self.assertRaises(FormatUnavailable): encode(value)
        too_many = deepcopy(self.examples['A11']['compact'])
        too_many['b'] = [[i, [1, 1, 1, 2], 'h', 'Reader', 'edit'] for i in range(33)]
        with self.assertRaises(FormatUnavailable): decode(too_many)
        near_limit = {'x': 'a' * (16384 - 8)}
        self.assertEqual(len(wire(near_limit).encode()), 16384)
        with self.assertRaises(FormatUnavailable): encode(near_limit)

    def test_auto_compares_whole_envelopes_without_a_token_claim(self):
        for row in self.examples.values():
            full = row['expected_full']
            compact, expanded, selected = [encode(full, style=style) for style in ('compact', 'expanded', 'auto')]
            self.assertEqual(len(wire(selected).encode()), min(len(wire(compact).encode()), len(wire(expanded).encode())))
            self.exact(decode(selected), full)
        with self.assertRaises(FormatUnavailable): encode({}, style='unknown')


if __name__ == '__main__': unittest.main()
