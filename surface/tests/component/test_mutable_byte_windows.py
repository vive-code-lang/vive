"""Independent window Source contracts; actual Core/native observations separate."""
from contextlib import contextmanager
from copy import deepcopy
import json
from pathlib import Path
import re
import subprocess
import tempfile
import unittest
from unittest.mock import patch
from surface.tools.native_frontend import BINARY

from surface.tests.native import Diagnostic, Provider, export, load
from surface.tools import context
from surface.tests.fixtures.byte_views import mutable_interface as interface

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/libraries/mutable-bytes/windows'
PARENT = HERE.parent


class MutableByteWindows(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = json.loads((HERE / 'CASES.json').read_text())

    def setUp(self):
        original = subprocess.Popen
        def guarded(argv, *args, **kwargs):
            if argv not in (['git', 'hash-object', '--no-filters', '--stdin'], [str(BINARY), 'serve']):
                raise AssertionError('Source-only gate cannot execute Core/native tools')
            return original(argv, *args, **kwargs)
        guard = patch.object(subprocess, 'Popen', side_effect=guarded)
        guard.start(); self.addCleanup(guard.stop)
        guard = patch('surface.tools.core_interface.read_projection',
                      side_effect=AssertionError('Source-only gate cannot query providers'))
        guard.start(); self.addCleanup(guard.stop)

    @contextmanager
    def checked(self, source=None):
        if source is None:
            source = (HERE / 'candidate.vive').read_text()
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            path = root / 'source.vive'; path.write_text(source)
            # Existing semantic fixture, not a fresh checked-provider claim.
            library = Provider.for_source(PARENT / 'provider.vive', deepcopy(interface()), root)
            yield load(path, library)

    def emit(self, checked, entry, style):
        return export(checked, entry, calls=style)

    def test_manual_packet_keeps_Result_and_cohort_boundaries(self):
        rows = self.cases['original_rows']
        self.assertEqual(len(rows), 14)
        self.assertEqual(len(self.cases['additive_loop_rows']), 1)
        self.assertEqual(len(self.cases['native_only']), 1)
        self.assertEqual(self.cases['result_transport']['tags'], {'Ok': 0, 'Err': 1})
        with self.checked() as checked:
            self.assertEqual(checked.functions['refusing_child']['result'], {'Result': ['Byte', 'Code']})
        indexed = {row['id']: row for row in rows}
        self.assertEqual(len(indexed), 14)
        self.assertEqual(indexed['W04-parent-restored-after-child-Err']['expected_words'], [0, 619])
        self.assertEqual(indexed['W09-provider-child-relative-refusal']['expected_words'], [1, 7])
        self.assertEqual(indexed['W13-window-write-then-ordinary-Err']['expected_words'], [1, 19])
        self.assertEqual(indexed['W10-endpoints-before-later-value']['final_bytes'], [103, 102, 104, 40, 50, 60])
        self.assertEqual(indexed['W11-invalid-geometry-skips-later-value']['final_bytes'], [101, 102, 30, 40, 50, 60])
        self.assertEqual(indexed['W14-nested-window-outside-immediate-parent']['expected_words'], [])
        loop = self.cases['additive_loop_rows'][0]
        self.assertEqual(loop['expected_words'], [0, 2])
        self.assertEqual(loop['final_bytes'], [10, 20, 9, 9, 50, 60])
        self.assertEqual(self.cases['native_only'][0]['duplicate_of'], 'W06-empty-root-window')

    def test_public_contracts_match_independent_API_literals(self):
        with self.checked() as checked:
            for entry, expected in self.cases['api_literals'].items():
                with self.subTest(entry=entry):
                    self.assertEqual(checked.api(entry), expected)

    def test_mutable_carriers_and_checked_helper_frames_for_both_requests(self):
        framed = {'measure', 'nested', 'recovered', 'loop_window'}
        with self.checked() as checked:
            for entry in self.cases['entries']:
                products = {}
                for style in ('inline', 'shared'):
                    with self.subTest(entry=entry, style=style):
                        code, mapping = self.emit(checked, entry, style)
                        products[style] = code
                        self.assertTrue(mapping)
                        self.assertIn(':mutbytes', code)
                        children = re.findall(r'(?m)^  bytes\.window (\w+) (\w+) (\w+) (\w+) else (\w+)$', code)
                        if children:
                            for child, _, _, extent, _ in children:
                                self.assertRegex(code, rf'(?m)^  sub {extent} ')
                                self.assertRegex(code, rf'(?m)^  call \w+ [^\n]*\b{child}\b')
                                self.assertRegex(code, rf'(?m)^  drop {child}$')
                        else:
                            self.assertRegex(code, r'\b\w+\[\w+,\w+\]')
                        self.assertTrue(all(1 <= row['core_line'] <= len(code.splitlines()) for row in mapping))
                        for procedure in re.split(r'(?m)^(?:private )?proc ', code)[1:]:
                            header, *body = procedure.splitlines()
                            roots = set(re.findall(r'\b(\w+):mutbytes\b', header))
                            self.assertLessEqual(len(roots), 1)
                            for line in body:
                                words = line.split()
                                if words and words[0] in ('set', 'move', 'drop', 'clear'):
                                    self.assertTrue(set(words[1:]).isdisjoint(roots), line)
                if entry in framed:
                    self.assertEqual(products['inline'], products['shared'])

    def test_old_single_window_refusal_is_explicit_positive_adoption_only(self):
        old = json.loads((PARENT / 'CASES.json').read_text())
        historical = next(row for row in old['source_refusals'] if row['id'] == 'S03-mutable-window')
        adoption = json.loads((HERE / 'ADOPTION.json').read_text())
        self.assertEqual(len(adoption['cases']), 1)
        selected = adoption['cases'][0]
        self.assertEqual(selected['id'], historical['id'])
        self.assertEqual(selected['historical_code'], historical['proposed_code'])
        self.assertEqual(selected['source'], historical['files']['source.vive'])
        self.assertEqual(historical['proposed_code'], 'S_VIEW')
        with self.checked(selected['source']) as checked:
            for style in ('inline', 'shared'):
                self.assertIn(':mutbytes', self.emit(checked, 'run', style)[0])

    def test_new_refusals_do_not_grant_stored_or_readonly_descriptors(self):
        # Chaining is valid expression syntax. The second window lacks
        # the incoming root required by the callee.
        current = {'R02-returned-window': 'S_TYPE', 'R06-chained-window-value': 'S_VIEW'}
        for row in self.cases['source_refusals']:
            if row['id'] == 'R04-multiple-edit-roots':
                with self.checked(row['source']): pass
                continue
            with self.subTest(case=row['id']):
                with self.assertRaises(Diagnostic) as caught:
                    with self.checked(row['source']):
                        pass
                self.assertEqual(caught.exception.code, current.get(row['id'], row['proposed_code']))

    def test_context_keeps_mutable_roles_and_closed_helper_dependencies(self):
        with self.checked() as checked:
            description = context.describe(checked, 'nested', dependencies=True)
            parameters = description['functions']['nested']['parameters']
            self.assertEqual(parameters, [['input', 'Bytes', 'edit'], ['first', 'Index'],
                                          ['last', 'Index'], ['value', 'Value']])
            self.assertEqual(description['functions']['nested']['result'], 'Result[Count,Code]')
            self.assertIn('nested_child', description['functions'])
            self.assertIn('store_byte', description['functions'])
            self.assertIn('byte_length', description['functions'])
            self.assertEqual(description['domains']['Byte'], [0, 255])
            self.assertEqual(description['domains']['Code'], [0, 31])
            json.dumps(description)


if __name__ == '__main__':
    unittest.main()
