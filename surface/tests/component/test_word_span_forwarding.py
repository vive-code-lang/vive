"""Frozen whole-root Words aliases; Source-only gates, runtime separate."""
from contextlib import contextmanager
from copy import deepcopy
import importlib.util
import json
import os
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, declarations, export, load, request
from surface.tests.component import test_word_span_modules as module_tests
from surface.tests.component import test_word_span_helper_windows as helper_tests
from surface.tests.component import test_byte_forwarding as byte_tests
from surface.tools import context

ROOT = Path(os.environ['VIVE_SOURCE_ROOT']) if 'VIVE_SOURCE_ROOT' in os.environ else Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/libraries/word-spans/forwarding'


def sources(form='alias', family='main'):
    if family == 'main':
        directory = HERE if form == 'alias' else HERE / 'explicit'
        library = 'word_forward_library.vive'
    elif family == 'provider-free':
        directory = HERE / 'source-only' if form == 'alias' else HERE / 'source-only/explicit'
        library = 'word_forward_flags.vive'
    else:
        directory = HERE / 'nominal' / form
        library = 'word_forward_units.vive'
    return {name: (directory / name).read_text() for name in ['source.vive', library]}


class WordSpanForwarding(unittest.TestCase):
    setUp = module_tests.WordSpanModules.setUp

    @classmethod
    def setUpClass(cls):
        cls.cases = json.loads((HERE / 'CASES.json').read_text())
        cls.apis = json.loads((HERE / 'APIS.json').read_text())
        cls.refusals = json.loads((HERE / 'REFUSALS.json').read_text())
        spec = importlib.util.spec_from_file_location('word_forwarding_negative_actors', HERE / 'negative_actors.py')
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        cls.actors = module.actors()
        cls.observed_diagnostics = {}

    @contextmanager
    def checked(self, files=None, *, form='alias', family='main', provider=True,
                profile='readonly-bytes', data=None, provider_path=None):
        files = sources(form, family) if files is None else files
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name, text in files.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
            library = Provider.for_source(provider_path or HERE / 'provider.vive',
                                             deepcopy(helper_tests.interface() if data is None else data), root) if provider else None
            yield load(root / 'source.vive', library, source_profile=profile)

    def rejected(self, label, operation, expected_code=None):
        with self.assertRaises(Diagnostic) as caught:
            operation()
        code = caught.exception.code
        type(self).observed_diagnostics[label] = code
        if expected_code is not None:
            self.assertEqual(code, expected_code)

    def check_rejection(self, **options):
        with self.checked(**options):
            pass

    def test_additive_scalar_alias_with_unused_Words_helper_preserves_manual_API(self):
        directory = HERE / 'compatibility'
        expected = json.loads((directory / 'API.json').read_text())
        for form in ['alias', 'explicit']:
            files = {name: (directory / form / name).read_text()
                     for name in ['source.vive', 'values.vive']}
            with self.subTest(form=form), self.checked(files, provider=False) as value:
                self.assertEqual(value.api('run'), expected)

    def test_exact_seven_alias_explicit_contracts_and_root_parameter_order(self):
        self.assertEqual(len(self.apis['entries']), 5)
        self.assertEqual(len(self.apis['control_entries']), 2)
        self.assertEqual(self.cases['new_numerical_holdouts'], 0)
        self.assertEqual((HERE / 'provider.vive').read_bytes(), (HERE.parent / 'helpers/provider.vive').read_bytes())
        for form in ['alias', 'explicit']:
            with self.subTest(form=form), self.checked(form=form) as value:
                for entry, expected in self.apis['entries'].items():
                    self.assertEqual(value.api(entry), expected)
                    self.assertEqual(value.functions[entry]['access'], {'words': 'view'})
                self.assertEqual([name for name, _ in value.functions['reordered']['parameters']], ['index', 'words'])
                self.assertEqual([name for name, _ in value.functions['at_one']['parameters']], ['words'])
            for family, key in [('provider-free', 'source_only'), ('nominal', 'nominal')]:
                with self.subTest(form=form, family=family), self.checked(form=form, family=family, provider=False) as value:
                    self.assertEqual(value.api('run'), self.apis['control_entries'][key])
                    if family == 'nominal':
                        self.assertEqual(value.functions['run']['access'], {})

    def test_both_emission_routes_keep_whole_root_spans_and_source_maps(self):
        for form in ['alias', 'explicit']:
            with self.checked(form=form) as value:
                for entry in self.apis['entries']:
                    for route in ['inline', 'shared']:
                        with self.subTest(form=form, entry=entry, route=route):
                            core, mapping = export(value, entry, calls=route)
                            self.assertIn(':span', core)
                            self.assertNotIn('span.open ', core)
                            self.assertEqual({row['source'] for row in mapping}, {'source.vive', 'word_forward_library.vive'})
                            self.assertTrue(all(1 <= row['core_line'] <= len(core.splitlines()) for row in mapping))

    def test_static_context_keeps_bound_values_order_modes_and_original_declarations(self):
        with self.checked() as value:
            parsed = declarations(sources()['source.vive'])
            for entry, bound in [('at_index', []), ('at_one', [['index', 1]]),
                                 ('reordered', []), ('yes', [['enabled', True]]), ('no', [['enabled', False]])]:
                functions = context.describe(value, entry, dependencies=True)['functions']
                root = functions[entry]
                self.assertEqual(root['bound_literals'], bound)
                self.assertEqual(root['body'], 'static forwarding declaration')
                self.assertIn('pub ' + entry + ' = lib.', root['declaration'])
                expected = deepcopy(self.apis['entries'][entry]['functions'][entry]['parameters'])
                for parameter in expected:
                    if parameter[1] == 'Words':
                        parameter.append('view')
                self.assertEqual(root['parameters'], expected)
                decl = parsed[entry]
                self.assertEqual(decl['body']['kind'], 'forwarding')
                self.assertTrue(value.functions[entry]['calls'])
        with self.checked(form='explicit') as value:
            parsed = declarations(sources('explicit')['source.vive'])
            for entry in self.apis['entries']:
                self.assertEqual(parsed[entry]['body']['kind'], 'statements')
                self.assertTrue(value.functions[entry]['calls'])

    def test_forwarding_actors_follow_lexical_and_parameter_contracts(self):
        policy = {row['id'].split('-', 1)[0] for row in self.refusals['source']}
        self.assertEqual(len(policy), 15)
        self.assertEqual({row['policy_id'] for row in self.actors}, policy)
        self.assertEqual(len({row['id'] for row in self.actors}), len(self.actors))
        for actor in self.actors:
            if actor['id'] == 'R13-two-roots':
                with self.assertRaises(Diagnostic) as caught, self.checked(files=actor['files'], provider=actor['provider']): pass
                self.assertEqual(caught.exception.code, 'S_ARITY')
                continue
            if actor['id'] in {'R11-third-module', 'R11-extra-alias', 'R12-unused-Bytes'}:
                with self.checked(files=actor['files'], provider=actor['provider']): pass
                continue
            if actor['id'] == 'R10-unused-window':
                # S-MODULE-009 adopts this exact historical packet separately.
                adoption = json.loads((HERE.parent / 'window-forwarding/ADOPTION.json').read_text())['additional_original']
                self.assertEqual(actor['id'], adoption['actor'])
                with self.checked(files=actor['files'], provider=actor['provider']):
                    pass
                continue
            local_errors = {'R02-prototype-target': 'S_LIBRARY', 'R12-unused-host': 'S_TYPE',
                            'R12-unused-resource': 'S_OPERATION', 'R14-count-loop': 'S_INFERENCE'}
            with self.subTest(actor=actor['id']):
                self.rejected(actor['id'], lambda actor=actor: self.check_rejection(
                    files=actor['files'], provider=actor['provider']), local_errors.get(actor['id'], actor['expected_code']))
        self.rejected('raw-profile', lambda: self.check_rejection(profile='control'))

    def test_existing_Bytes_aliases_and_exact_window_forwarding_adoption(self):
        packet = json.loads((byte_tests.HERE / 'CASES.json').read_text())
        for explicit in [False, True]:
            with self.subTest(explicit=explicit), self.checked(
                    byte_tests.files_for(packet, explicit=explicit), data=byte_tests.interface(),
                    provider_path=byte_tests.HERE / 'packet/provider.vive') as value:
                for entry, expected in packet['api_literals'].items():
                    self.assertEqual(value.api(entry), expected)
        path = HERE.parent / 'modules/negative_actors.py'
        spec = importlib.util.spec_from_file_location('word_window_module_actors', path)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        actor = next(row for row in module.actors() if row['policy_id'] == 'F13')
        adoption = json.loads((HERE.parent / 'window-forwarding/ADOPTION.json').read_text())
        self.assertEqual(actor['id'], adoption['original']['actor'])
        with self.checked(files=actor['files'], provider=actor['provider']) as value:
            self.assertIn(adoption['selected_entry'], value.functions)

    def test_forwarding_resolution_uses_current_lexical_graph(self):
        files = sources()
        client, library = 'source.vive', 'word_forward_library.vive'
        imported = 'import word_forward_library as lib;'
        changes = [
            (client, 'module word_forward_client;', '', 'S_SYNTAX'),
            (library, 'module word_forward_library;', 'module word_forward_client;', 'S_IMPORT'),
            (library, 'pub domain Index=', 'pub domain PastIndex=', None),
            (library, 'pub read_helper(', 'pub old_helper(', None),
            (client, 'lib.read_helper()', 'lib.absent()', None),
            (client, imported, '', None),
            (client, imported, 'import missing as lib;', 'S_IMPORT'),
            (client, imported, imported + imported, 'S_IMPORT'),
            (client, imported, 'import word_forward_library as old;', None),
            (library, 'module word_forward_library;', 'module word_forward_library; import word_forward_library;', 'S_IMPORT'),
            (library, 'pub read_helper(', 'read_helper(', 'S_VISIBILITY'),
            (library, '{ return read_at(words,index); }', ';', 'S_LIBRARY'),
            (library, 'pub read_helper(view words:Words,index:Index)->Read { return read_at(words,index); }',
                      'pub read_helper = read_order();', None),
            (library, 'read_helper(view words:Words', 'read_helper(edit words:Words', 'S_VIEW'),
            (client, 'lib.read_helper()', 'lib.read_helper(words:0)', 'S_FORWARD'),
        ]
        for name, before, after, code in changes:
            with self.subTest(file=name, change=after):
                self.rejected('source:' + after, lambda: self.check_rejection(
                    files=module_tests.edited(files, name, before, after)), code)
        for name in (client, library):
            with self.subTest(projection=name):
                self.rejected('projection:' + name, lambda: self.check_rejection(
                    files={**files, name: files[name] + '\ncore {missing}->Bool;'}))

    def test_forwarding_replay_reads_both_files_again(self):
        files = sources()
        client, library = 'source.vive', 'word_forward_library.vive'
        with self.checked(files=files) as program:
            self.assertEqual(request('api', **program.fields, files=files, entry='reordered'),
                             self.apis['entries']['reordered'])
            edits = [
                (client, files[client], 'module word_forward_client;'),
                (library, files[library], 'module word_forward_library;'),
                (library, 'pub read_helper(', 'pub obsolete('),
                (library, 'pub domain Index=', 'pub domain OriginalIndex='),
                (library, 'pub domain Index=', 'pub domain Index=0..1; pub domain Index='),
                (client, 'as lib;', 'as other;'),
                (library, 'pub read_order(', 'read_order('),
                (client, 'lib.read_order()', 'stale.read_order()'),
                (library, 'module word_forward_library;', 'module word_forward_library; core {missing}->Bool;'),
                (library, 'pub read_order(', 'pub renamed('),
            ]
            for name, before, after in edits:
                with self.subTest(file=name, change=after):
                    changed = module_tests.edited(files, name, before, after)
                    self.rejected('reloaded:' + after, lambda: request(
                        'emit-core-export', **program.fields, files=changed, entry='reordered'))

    def test_retargeting_and_rebinding_change_the_generated_forwarder(self):
        files = sources()
        client, library = 'source.vive', 'word_forward_library.vive'
        # Valid edits must propagate into both the public contract and the body.
        changes = [
            ('at_index', 'lib.read_helper()', 'lib.read_order()', 'reordered'),
            ('at_index', 'lib.read_helper()', 'lib.flag(enabled:true)', 'yes'),
        ]
        for entry, before, after, reference in changes:
            with self.subTest(target=after), self.checked(files=module_tests.edited(files, client, before, after)) as value:
                actual = value.api(entry)['functions'][entry]
                self.assertEqual(actual, self.apis['entries'][reference]['functions'][reference])
                body = context.describe(value, entry, dependencies=True)['functions'][entry]
                self.assertIn(after, body['declaration'])
                self.assertTrue(export(value, entry)[0])
        changed = module_tests.edited(files, client, 'read_helper(index:1)', 'read_helper(index:0)')
        with self.checked(files=changed) as changed_program, self.checked() as original:
            info = context.describe(changed_program, 'at_one')['functions']['at_one']
            self.assertEqual(info['bound_literals'], [['index', 0]])
            self.assertNotEqual(export(changed_program, 'at_one')[0].splitlines()[1:],
                                export(original, 'at_one')[0].splitlines()[1:])
        explicit = sources('explicit')
        for name, before, after in [
            (client, 'lib.read_helper()', 'lib.read_at()'),
            (client, 'lib.read_helper()', 'lib.read_helper(words:0)'),
            (library, 'pub read_helper(', 'read_helper('),
            (library, 'read_helper(view words:Words', 'read_helper(edit words:Words'),
            (library, 'read_helper(view words:Words', 'read_helper(view words:Bytes'),
            (library, 'read_helper(view words:Words,index:Index)->Read', 'read_helper(view words:Words,index:Index)->Bool'),
        ]:
            with self.subTest(file=name, change=after):
                self.rejected('contract:' + after, lambda: self.check_rejection(
                    files=module_tests.edited(files, name, before, after)))
        for before, after in [
            ('words,index);', 'index,words);'),
            ('index:lib.Index)->lib.Read', 'index:lib.Value)->lib.Read'),
        ]:
            with self.subTest(explicit=after):
                self.rejected('explicit:' + after, lambda: self.check_rejection(
                    files=module_tests.edited(explicit, client, before, after)))


if __name__ == '__main__':
    unittest.main()
