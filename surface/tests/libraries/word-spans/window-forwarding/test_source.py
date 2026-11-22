"""Frozen window aliases: actual Source admission/API/emission; runtime separate."""
from contextlib import contextmanager
import importlib.util
import json
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, Provider, declarations, export
from surface.tests.structured_support import count_nodes, project
from surface.tests.component import test_word_span_helper_windows as helpers
from surface.tests.component import test_word_span_modules as modules
from surface.tools import context

HERE = Path(__file__).resolve().parent


def sources(form='alias', family='main'):
    directory = HERE if family == 'main' else HERE / 'source-only'
    library = 'word_window_library.vive' if family == 'main' else 'word_window_flags.vive'
    if form == 'explicit':
        directory = directory / 'explicit'
    return {name: (directory / name).read_text() for name in ['source.vive', library]}


def actor_module(path):
    spec = importlib.util.spec_from_file_location('historical_word_actor', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class WordWindowAliases(unittest.TestCase):
    setUp = modules.WordSpanModules.setUp

    @classmethod
    def setUpClass(cls):
        cls.apis = json.loads((HERE / 'APIS.json').read_text())
        cls.cases = json.loads((HERE / 'CASES.json').read_text())

    @contextmanager
    def checked(self, files=None, *, form='alias', family='main', provider=True):
        files = sources(form, family) if files is None else files
        library = Provider.for_source(HERE / 'provider.vive', helpers.interface()) if provider else None
        yield project(files, library)

    def test_alias_explicit_manual_APIs_and_bound_contract(self):
        self.assertEqual(self.cases['new_numerical_holdouts'], 0)
        self.assertEqual(self.cases['new_Core_baselines'], 0)
        for form in ['alias', 'explicit']:
            with self.subTest(form=form), self.checked(form=form) as value:
                for entry, expected in self.apis['entries'].items():
                    self.assertEqual(value.api(entry), expected)
                self.assertEqual([name for name, _ in value.functions['read_one']['parameters']], ['input'])
                self.assertEqual(value.functions['read_one']['access'], {'input': 'view'})
            with self.subTest(form=form, provider=False), self.checked(form=form, family='provider-free', provider=False) as value:
                self.assertEqual(value.api('run'), self.apis['control_entries']['source_only'])

    def test_frozen_reuse_bindings_and_exact_adoptions(self):
        helper_cases = json.loads((HERE.parent / 'helpers/CASES.json').read_text())
        self.assertEqual(len(self.cases['normal']), 9)
        for row in self.cases['normal'] + self.cases['controls']:
            reused = next(item for item in helper_cases[row['reuse']['group']] if item['id'] == row['reuse']['id'])
            if row['entry'] == 'read_one':
                self.assertEqual(reused['inputs'], [row['bound_literals'][key] for key in ['first', 'last', 'index']])
                self.assertEqual(row['public_input_indices'], [])
            else:
                self.assertEqual([reused['inputs'][i] for i in row['public_input_indices']], reused['inputs'])
        adoption = json.loads((HERE / 'ADOPTION.json').read_text())
        for original, mapping, entry in [(adoption['original'], adoption['files'], adoption['selected_entry']),
                                         (adoption['additional_original'], adoption['additional_original']['files'],
                                          adoption['additional_original']['selected_entry'])]:
            actor = next(row for row in actor_module(HERE / original['path']).actors() if row['id'] == original['actor'])
            files = {name: (HERE / path).read_text() for name, path in mapping.items()}
            self.assertEqual(files, actor['files'])
            with self.subTest(adoption=original['actor']), self.checked(files) as value:
                self.assertIn(entry, value.functions)
                self.assertTrue(value.functions[entry]['access'])

    def test_reachable_helper_windows_force_real_frames_under_inline_requests(self):
        for form in ['alias', 'explicit']:
            with self.checked(form=form) as value:
                for entry in ['scalar_window', 'read_window', 'nested', 'reuse_parent', 'guard_window', 'ordered', 'read_one']:
                    for route in ['inline', 'shared']:
                        with self.subTest(form=form, entry=entry, route=route):
                            core, mapping = export(value, entry, calls=route)
                            lines = [line.split() for line in core.splitlines()]
                            # A child window crosses a real Surface helper call in each mode.
                            helpers = {words[words.index('proc') + 1] for words in lines if 'proc' in words}
                            windows = {words[1] for words in lines if words[:1] == ['span.open']}
                            self.assertTrue(windows)
                            self.assertTrue(any(words[:1] == ['call'] and words[1] in helpers
                                                and windows.intersection(words[2:]) for words in lines))
                            self.assertEqual({row['source'] for row in mapping}, {'source.vive', 'word_window_library.vive'})
                            self.assertTrue(all(1 <= row['core_line'] <= len(core.splitlines()) for row in mapping))

    def test_context_preserves_original_alias_and_bound_values(self):
        with self.checked() as value:
            described = context.describe(value, 'read_one', dependencies=True)['functions']['read_one']
            self.assertEqual(described['bound_literals'], [['first', 1], ['last', 3], ['index', 0]])
            self.assertEqual(described['body'], 'static forwarding declaration')
            self.assertIn('lib.read_window(first:1,last:3,index:0)', described['declaration'])
            self.assertEqual(described['parameters'], [['input', 'Words', 'view']])

    def test_remaining_source_exclusions_include_unused_declarations(self):
        base = sources()
        lib = 'word_window_library.vive'
        alias = 'pub read_window = lib.read_window();'
        changes = {
            'private-target': (lib, 'pub read_window(', 'read_window('),
            'prototype-target': (lib, 'pub read_window(view input:Words,first:Index,last:Index,index:Index)->Read {\n  return read_helper(input[first..last],index);\n}', 'pub read_window(view input:Words,first:Index,last:Index,index:Index)->Read;'),
            'bound-root': ('source.vive', alias, 'pub read_window = lib.read_window(input:0);'),
            'wrong-literal': ('source.vive', alias, 'pub read_window = lib.read_window(first:true);'),
            'outside-domain': ('source.vive', alias, 'pub read_window = lib.read_window(first:4294967296);'),
            'unknown-formal': ('source.vive', alias, 'pub read_window = lib.read_window(absent:0);'),
        }
        for label, (name, old, new) in changes.items():
            self.assertIn(old, base[name])
            files = dict(base); files[name] = files[name].replace(old, new, 1)
            with self.subTest(defect=label), self.assertRaises(Diagnostic), self.checked(files):
                pass
        for suffix in ['unused(view row:host Row)->Bool{return true;}',
                       'resource Handle;', 'unused()->Bool{for i in 0..1 {} return true;}']:
            files = dict(base); files[lib] += '\n' + suffix + '\n'
            with self.subTest(unused=suffix), self.assertRaises(Diagnostic), self.checked(files):
                pass

    def test_two_import_aliases_share_one_window_helper(self):
        files = sources()
        declaration = 'import word_window_library as lib;'
        files['source.vive'] = files['source.vive'].replace(
            declaration, declaration + '\nimport word_window_library as other;'
        ).replace('lib.read_window(first:', 'other.read_window(first:')
        with self.checked(files) as checked:
            for entry in ('read_one', 'read_window'):
                self.assertEqual(checked.api(entry), self.apis['entries'][entry])
                export(checked, entry, calls='shared')

    def test_forwarding_declaration_names_its_target_and_preserves_argument_order(self):
        files = sources()
        alias = declarations(files['source.vive'])['read_one']
        body = alias['body']
        self.assertEqual(body['kind'], 'forwarding')
        self.assertEqual(body['target']['text'], 'lib.read_window')
        self.assertEqual([(row['formal']['text'], row['value']['value']) for row in body['bindings']],
                         [('first', 1), ('last', 3), ('index', 0)])
        with self.checked(files) as value:
            self.assertFalse(count_nodes(value))
            self.assertEqual(value.functions['read_one']['calls'], ['word_window_library.read_window'])

    def test_changed_target_and_literals_require_a_fresh_check(self):
        files = sources()
        api = self.apis['entries']['read_one']
        original = 'lib.read_window(first:1,last:3,index:0)'
        for target in ['lib.absent(first:1,last:3,index:0)', 'lib.read_window(first:1,last:true,index:0)']:
            with self.subTest(target=target):
                changed = {**files, 'source.vive': files['source.vive'].replace(original, target)}
                self.assertNotEqual(files, changed)
                with self.assertRaises(Diagnostic), self.checked(changed):
                    pass
        changed = {**files, 'source.vive': files['source.vive'].replace(original, original.replace('first:1', 'first:0'))}
        with self.checked(changed) as value:
            self.assertEqual(value.api('read_one'), api)
            row = context.describe(value, 'read_one')['functions']['read_one']
            self.assertIn(['first', 0], row['bound_literals'])


if __name__ == '__main__':
    unittest.main()
