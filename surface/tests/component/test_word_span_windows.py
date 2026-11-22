"""Independent provider-only Words-window Source gates; Core/runtime separate."""
from contextlib import contextmanager
from copy import deepcopy
import json
from pathlib import Path
import re
import tempfile
import unittest
from unittest.mock import patch

from surface.tests.native import Diagnostic, Provider, declarations, export, load, request
from surface.tools import context

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/libraries/word-spans/windows'


def interface():
    """Authored exact declarations for the three frozen provider procedures.

    These metadata controls do not assert real Core admission; Root executes
    the separate handwritten controls with fresh actual declarations.
    """
    def formal(name, kind, entry, good, bad):
        return dict(name=name, ty={'kind': kind}, entry=entry, ok=good, err=bad, loanFrom=None)

    def procedure(name, formals):
        return dict(name=name, params=[], keyParams=[], orderParams=[], formals=formals)

    return dict(nominals=[], procedures=[
        procedure('read_at', [formal('words', 'span', True, True, True),
                              formal('index', 'word', True, True, True),
                              formal('value', 'word', False, True, False)]),
        procedure('count_words', [formal('words', 'span', True, True, True),
                                  formal('length', 'word', False, True, False)]),
        procedure('report_error', [formal('words', 'span', True, True, True),
                                   formal('value', 'word', False, True, True)])])


class WordSpanWindows(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.apis = json.loads((HERE / 'APIS.json').read_text())['entries']
        cls.refusals = json.loads((HERE / 'REFUSALS.json').read_text())['cases']
        cls.adoption = json.loads((HERE / 'ADOPTION.json').read_text())

    def setUp(self):
        guard = patch('surface.tools.core_interface.read_projection',
                      side_effect=AssertionError('Source-only gate attempted a provider query'))
        guard.start()
        self.addCleanup(guard.stop)

    @contextmanager
    def checked(self, files=None, *, data=None, profile='readonly-bytes',
                provider=True):
        files = {'source.vive': (HERE / 'source.vive').read_text()} if files is None else files
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name, text in files.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
            library = Provider.for_source(HERE / 'provider.vive',
                                             deepcopy(interface() if data is None else data), root) if provider else None
            yield load(root / 'source.vive', library, source_profile=profile)

    def test_eight_independent_APIs_and_exact_incoming_root_types(self):
        self.assertEqual(len(self.apis), 8)
        with self.checked() as value:
            for entry, expected in self.apis.items():
                with self.subTest(entry=entry):
                    self.assertEqual(value.api(entry), expected)
                    self.assertEqual(value.functions[entry]['access'], {'input': 'view'})
                    self.assertEqual(value.functions[entry]['parameters'][0][1], 'Words')
            signature = value.functions['read_window']['parameters']
            body = declarations((HERE / 'source.vive').read_text())['read_window']['body']
            call = body['statements'][0]['value']
            self.assertEqual(call['name']['text'], 'read_at')
            window = call['args'][0]
            self.assertEqual(window['kind'], 'window')
            self.assertEqual(window['root']['kind'], 'name')
            root = window['root']['name']['text']
            self.assertEqual(dict(signature)[root], 'Words')
            self.assertEqual(value.functions['read_at']['parameters'][0], ['words', 'Words'])

    def test_both_emission_routes_use_real_span_children_and_valid_maps(self):
        with self.checked() as value:
            for entry in ['read_window', 'error_window', 'reuse_parent', 'ordered', 'extreme']:
                for strategy in ['inline', 'shared']:
                    with self.subTest(entry=entry, strategy=strategy):
                        core, mapping = export(value, entry, calls=strategy)
                        self.assertIn(':span', core)
                        self.assertIn('span.len ', core)
                        self.assertIn('span.open ', core)
                        self.assertNotIn(':bytes', core)
                        self.assertNotIn(':mutbytes', core)
                        self.assertIsNone(re.search(r'^\s*call .*\[', core, re.MULTILINE))
                        self.assertTrue(mapping)
                        for position in mapping:
                            self.assertTrue(1 <= position['core_line'] <= len(core.splitlines()))
                            self.assertGreaterEqual(position['line'], 1)
                            self.assertGreaterEqual(position['column'], 1)

    def test_focused_window_refusals_and_distinct_provider_admission(self):
        for row in self.refusals:
            if row['id'] == 'F01-original-helper-window':
                continue
            files = row.get('files', {'source.vive': row.get('source', '')})
            if row['id'] in ('F07-window-import-graph','F08-unused-Bytes-mixture'):
                with self.checked(files): pass
                continue
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                with self.checked(files):
                    pass
            self.assertEqual(caught.exception.code, row['expected'])
        derivative = self.adoption['provider_derivative']
        with self.checked({'source.vive': derivative['source']}) as value:
            self.assertEqual(value.api('run')['profile'], 'scalar-0-readonly-words')

    def test_fresh_provider_root_retention_kind_and_origin_are_required(self):
        with self.checked() as value:
            for name in ['read_at', 'count_words', 'report_error']:
                self.assertEqual(value.functions[name]['parameters'][0], ['words', 'Words'])
                self.assertEqual(value.functions[name]['access'], {'words': 'view'})
        for name in ['read_at', 'count_words', 'report_error']:
            for defect in ['missing-ok', 'missing-err', 'byte-kind', 'loan-origin']:
                data = interface()
                root = next(proc for proc in data['procedures'] if proc['name'] == name)['formals'][0]
                if defect == 'missing-ok':
                    root['ok'] = False
                elif defect == 'missing-err':
                    root['err'] = False
                elif defect == 'byte-kind':
                    root['ty'] = {'kind': 'bytes'}
                else:
                    root['loanFrom'] = 'other'
                with self.subTest(provider=name, defect=defect), self.assertRaises(Diagnostic) as caught:
                    with self.checked(data=data):
                        pass
                self.assertEqual(caught.exception.code, 'S_LIBRARY')

    def test_historical_helper_refusal_is_explicitly_adopted_and_whole_roots_hold(self):
        old = json.loads((HERE.parent / 'source-cases.json').read_text())
        original = next(row for row in old['cases'] if row['id'] == 'window-on-Words')
        self.assertEqual(self.adoption['original_case'], original)
        # This exact refusal belongs to the earlier provider-only slice. The
        # separately frozen helper slice deliberately adopts its unchanged Source.
        adoption = json.loads((HERE.parent / 'helpers/ADOPTION.json').read_text())
        expected = json.loads((HERE.parent / 'helpers/APIS.json').read_text())['control_entries']['historical']
        self.assertEqual(adoption['original_case'], original)
        self.assertEqual(adoption['adoption']['proposed_status'], 'admitted')
        with self.checked(original['files'], provider=False) as checked:
            self.assertEqual(checked.api('run'), expected)
        with self.checked() as value:
            for entry in ['whole_control', 'helper_control']:
                self.assertEqual(value.api(entry), self.apis[entry])
                for core, _ in [export(value, entry), export(value, entry, calls='shared')]:
                    self.assertNotIn('span.open ', core)
            description = context.describe(value, 'helper_control', dependencies=True)
            self.assertEqual(set(description['functions']), {'helper_control', 'keep', 'read_at'})
            self.assertEqual(description['functions']['keep']['parameters'][0], ['words', 'Words', 'view'])

    def test_profile_and_missing_provider_cannot_grant_window_admission(self):
        for options in [dict(profile='control'), dict(provider=False)]:
            with self.subTest(options=options), self.assertRaises(Diagnostic):
                with self.checked(**options):
                    pass

    def test_standalone_public_root_import_and_projection_admission(self):
        source = (HERE / 'source.vive').read_text()
        for label, changed in [
            ('missing public entry', source.replace('pub read_window(', 'read_window(')),
            ('unresolved import', source.replace('module word_windows;', 'module word_windows; import absent;')),
            ('undeclared projection', source + '\ncore {missing}->Bool;'),
        ]:
            with self.subTest(case=label), self.assertRaises(Diagnostic):
                with self.checked({'source.vive': changed}) as value:
                    value.api('read_window')

    def test_replay_uses_the_new_window_declarations(self):
        source = (HERE / 'source.vive').read_text()
        with self.checked() as original:
            self.assertEqual(request('api', **original.fields, source=source, entry='read_window'),
                             self.apis['read_window'])
            for changed in [
                'module word_windows;',
                source.replace('pub read_window(', 'pub changed_window('),
                source + '\nread_window()->Bool {return true;}',
                source.replace('return read_at(input[first..last],index);', 'return absent.read_at(input[first..last],index);'),
            ]:
                with self.subTest(change=changed[:80]), self.assertRaises(Diagnostic):
                    request('emit-core-export', **original.fields, source=changed, entry='read_window')


if __name__ == '__main__':
    unittest.main()
