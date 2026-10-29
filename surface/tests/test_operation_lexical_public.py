"""Public admission keeps complete receipts and independent wrong-value controls."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.operations.whole_read.lexical.modules.evidence import expand, validate_tools

ROOT = Path(__file__).resolve().parents[2]
RESULTS = ROOT / 'docs/spec/results/lexical-public'


class LexicalPublic(unittest.TestCase):
    def test_normal_tools_and_all_three_native_receivers(self):
        tools = json.loads((RESULTS / 'tools.json').read_text()); validate_tools(tools)
        runs = expand(json.loads((RESULTS / 'runtime.json').read_text()))
        self.assertEqual({r['source_revision'] for r in runs.values()}, {tools['source_revision']})

    def test_pre_admission_refusals_remain_historical_receipts(self):
        data = json.loads((ROOT / 'docs/research/results/operation-lexical-cli-closed.json').read_text())
        self.assertEqual(data['status'], 'closed-confirmed')
        self.assertFalse(data['public_admission']); self.assertFalse(data['native_execution'])
        self.assertEqual(data['source_revision'], data['core_tools_built_from'])
        self.assertEqual(len(data['commands']), 5)
        self.assertEqual(data['commands'][0]['exit_code'], 0)
        self.assertEqual([r['id'] for r in data['refusals']],
            ['selector-check', 'selector-context', 'explicit-exits-check', 'explicit-exits-context'])
        for command, refusal in zip(data['commands'][1:], data['refusals'], strict=True):
            self.assertEqual(command['exit_code'], 2)
            self.assertEqual(json.loads(command['stderr'])['diagnostic'], refusal['diagnostic'])
            self.assertEqual(refusal['diagnostic']['code'], 'S_SYNTAX')

    def test_missing_receipts_internal_routes_and_forged_context_fail(self):
        for kind in ('missing-refusal', 'internal', 'frame', 'admission'):
            data = json.loads((RESULTS / 'tools.json').read_text())
            if kind == 'missing-refusal': data['commands'].pop()
            elif kind == 'internal': data['route'] = 'modules.load(experimental_lexical=True)'
            elif kind == 'admission': data['public_admission'] = False
            else: data['cases'][0]['contract']['roles'][1]['anchor'] = 'other'
            with self.subTest(kind=kind), self.assertRaises((AssertionError, KeyError)):
                validate_tools(data)
        for kind in ('receipt', 'native', 'stale', 'contract'):
            data = json.loads((RESULTS / 'runtime.json').read_text())
            if kind == 'receipt': data['profiles'][0]['append_commands'].pop()
            elif kind == 'native': data['profiles'][0]['remove_commands'].append('baseline-clang_O2-run')
            elif kind == 'stale': data['provider_edits']['remove_commands'].append('reorder-stale-clang_O2-run')
            else: data['public_contract_fields']['admission'] = 'experimental-private-lexical-continuation'
            with self.subTest(kind=kind), self.assertRaises((AssertionError, KeyError)):
                expand(data)


if __name__ == '__main__':
    unittest.main()
