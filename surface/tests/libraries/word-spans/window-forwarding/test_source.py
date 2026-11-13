"""Frozen window aliases: actual Source admission/API/emission; runtime separate."""
from contextlib import contextmanager
from copy import deepcopy
from dataclasses import replace
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler import word_forwarding
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.pattern_bindings import nodes
from surface.compiler.profiles import SourceProfile
from surface.compiler.shared import emit_shared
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
    def checked(self, files=None, *, form='alias', family='main', provider=True, capture=False, poison=None):
        files = sources(form, family) if files is None else files
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name, text in files.items():
                (root / name).write_text(text)
            library = CoreLibrary.for_source(HERE / 'provider.vive', deepcopy(helpers.interface()), root) if provider else None
            seen = dict(calls=0)
            original = word_forwarding.preflight_word_forwarding

            def preflight(groups):
                groups = tuple(groups)
                if seen['calls'] == 0:
                    seen['original'] = deepcopy(groups)
                    if poison:
                        groups = poison(list(deepcopy(groups)))
                seen['calls'] += 1
                return original(groups)

            def receive(*args, **kwargs):
                if kwargs.get('parsed') is not None:
                    seen['parsed'] = deepcopy(kwargs['parsed'])
                return Checked(*args, **kwargs)

            with patch('surface.compiler.word_forwarding.preflight_word_forwarding', side_effect=preflight), patch(
                    'surface.compiler.modules.Checked', side_effect=receive):
                value = load(root / 'source.vive', library, source_profile=SourceProfile.READONLY_BYTES)
            yield (value, root, library, seen) if capture else value

    def test_alias_explicit_manual_APIs_and_bound_contract(self):
        self.assertEqual(self.cases['new_numerical_holdouts'], 0)
        self.assertEqual(self.cases['new_Core_baselines'], 0)
        for form in ['alias', 'explicit']:
            with self.subTest(form=form), self.checked(form=form) as value:
                for entry, expected in self.apis['entries'].items():
                    self.assertEqual(value.api(entry), expected)
                self.assertEqual([p.text for p, _ in value.functions['read_one'].params], ['input'])
                self.assertEqual(value.functions['read_one'].modes, {'input': 'view'})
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
                self.assertTrue(value.functions[entry].modes)

    def test_reachable_helper_windows_force_real_frames_under_inline_requests(self):
        for form in ['alias', 'explicit']:
            with self.checked(form=form) as value:
                for entry in ['scalar_window', 'read_window', 'nested', 'reuse_parent', 'guard_window', 'ordered', 'read_one']:
                    for route in ['inline', 'shared']:
                        with self.subTest(form=form, entry=entry, route=route):
                            core, mapping = Emitter(value).program_export(entry) if route == 'inline' else emit_shared(value, entry)
                            self.assertIn('span.open ', core)
                            self.assertIn('surface_span_frame_', core)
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
            'duplicate-edge': ('source.vive', 'import word_window_library as lib;', 'import word_window_library as lib;\nimport word_window_library as other;'),
        }
        for label, (name, old, new) in changes.items():
            self.assertIn(old, base[name])
            files = dict(base); files[name] = files[name].replace(old, new, 1)
            with self.subTest(defect=label), self.assertRaises(Diagnostic), self.checked(files):
                pass
        for suffix in ['unused(view bytes:Bytes)->Bool{return true;}', 'unused(view row:host Row)->Bool{return true;}',
                       'resource Handle;', 'unused()->Bool{for i in 0..1 {} return true;}',
                       'unused(view words:Words,view other:Words)->Bool{return true;}']:
            files = dict(base); files[lib] += '\n' + suffix + '\n'
            with self.subTest(unused=suffix), self.assertRaises(Diagnostic), self.checked(files):
                pass

    def test_original_authority_precedes_expansion_in_window_graph_without_counts(self):
        def mutation(label):
            def poison(groups):
                client = next(i for i,g in enumerate(groups) if g.module == 'word_window_client')
                library = next(i for i,g in enumerate(groups) if g.module == 'word_window_library')
                if label == 'empty-imports-aliases':
                    groups[client] = replace(groups[client], imports=frozenset(), aliases=())
                elif label == 'private-target':
                    groups[library] = replace(groups[library], public=groups[library].public - {'read_window'})
                elif label == 'target-prototype':
                    groups[library].functions['read_window'].body = None
                else:
                    groups[client] = replace(groups[client], **{label: None})
                return groups
            return poison
        with self.checked(capture=True) as (value, root, library, seen):
            self.assertFalse(any(node.kind == 'for' for fn in value.functions.values() for node in nodes(fn.body)))
            client = next(g for g in seen['original'] if g.module == 'word_window_client')
            self.assertIsNone(client.functions['read_window'].body)
        for label in ['module', 'public', 'imports', 'projections', 'aliases', 'empty-imports-aliases', 'private-target', 'target-prototype']:
            with self.subTest(defect=label), self.assertRaises(Diagnostic), self.checked(poison=mutation(label)):
                pass

    def test_current_Linked_authority_and_generated_arguments_are_revalidated(self):
        with self.checked(capture=True) as (value, root, library, seen):
            source = (root / 'source.vive').read_text()
            for label in ['empty', 'missing-library', 'overlap', 'omitted-function', 'hidden-target', 'retarget',
                          'mode', 'canonical-type', 'generated-argument', 'changed-bound']:
                parsed = deepcopy(seen['parsed']); parts = parsed.count_authority
                lib = next(p for p in parts if p.module == 'word_window_library')
                alias = parsed.functions['read_window']
                if label == 'empty': parsed.count_authority = ()
                elif label == 'missing-library': parsed.count_authority = tuple(p for p in parts if p is not lib)
                elif label == 'overlap': parsed.count_authority = (*parts, lib)
                elif label == 'omitted-function': parsed.count_authority = tuple(replace(p, functions=p.functions - {'word_window_library.read_window'}) if p is lib else p for p in parts)
                elif label == 'hidden-target': parsed.count_authority = tuple(replace(p, public=p.public - {'word_window_library.read_window'}) if p is lib else p for p in parts)
                elif label == 'retarget': alias.forwarding.target = replace(alias.forwarding.target, text='lib.read_helper')
                elif label == 'mode': alias.modes['input'] = 'edit'
                elif label == 'canonical-type': alias.annotations['index'] = 'word_window_library.Value'
                elif label == 'generated-argument': alias.body[0].children[0].children.reverse()
                else:
                    literal = parsed.functions['read_one'].forwarding.bindings[0][1]
                    literal.value = 0; literal.token = replace(literal.token, text='0')
                with self.subTest(defect=label), self.assertRaises(Diagnostic):
                    Checked(source, library, parsed=parsed, source_profile=SourceProfile.READONLY_BYTES)


if __name__ == '__main__':
    unittest.main()
