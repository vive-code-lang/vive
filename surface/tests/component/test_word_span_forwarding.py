"""Frozen whole-root Words aliases; Source-only gates, runtime separate."""
from contextlib import contextmanager
from copy import deepcopy
from dataclasses import replace
import importlib.util
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler import word_forwarding
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Checked, Diagnostic, Emitter, Node, Token
from surface.compiler.modules import load
from surface.compiler.pattern_bindings import nodes
from surface.compiler.profiles import SourceProfile
from surface.compiler.shared import emit_shared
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


def bound_root(fn):
    fn.forwarding.bindings.append((Token('words', 1, 1), Node('int', Token('0', 1, 1), value=0)))


def poison_original(groups, defect):
    groups = list(deepcopy(groups))
    client = next(index for index, group in enumerate(groups) if group.module == 'word_forward_client')
    library = next(index for index, group in enumerate(groups) if group.module == 'word_forward_library')
    alias = groups[client].functions['at_index']
    target = groups[library].functions['read_helper']
    if isinstance(defect, tuple):
        owner, field = defect
        index = client if owner == 'client' else library
        groups[index] = replace(groups[index], **{field: None})
    elif defect == 'duplicate-module':
        groups[library] = replace(groups[library], module='word_forward_client')
    elif defect == 'missing-declared-member':
        groups[library] = replace(groups[library], declared=groups[library].declared - {'Index'})
    elif defect == 'missing-target-function':
        del groups[library].functions['read_helper']
    elif defect == 'public-outside-current':
        groups[client] = replace(groups[client], public=groups[client].public | {'absent'})
    elif defect == 'function-key-name':
        target.name = 'stale'
    elif defect in ['empty-alias', 'unknown-alias', 'self-alias', 'duplicate-alias']:
        aliases = {'empty-alias': (), 'unknown-alias': (('lib', 'absent'),),
                   'self-alias': (('lib', 'word_forward_client'),),
                   'duplicate-alias': (('lib', 'word_forward_library'), ('lib', 'word_forward_library'))}[defect]
        groups[client] = replace(groups[client], aliases=aliases)
    elif defect == 'imports-alias-disagreement':
        groups[client] = replace(groups[client], imports=frozenset({'lib', 'extra'}))
    elif defect == 'coherent-empty-aliases-imports':
        groups[client] = replace(groups[client], aliases=(), imports=frozenset())
    elif defect == 'target-not-lexically-public':
        groups[library] = replace(groups[library], public=groups[library].public - {'read_helper'})
        target.public = True
    elif defect == 'target-prototype':
        target.body = None
    elif defect == 'target-forwarding-metadata':
        target.forwarding = deepcopy(alias.forwarding)
    elif defect == 'target-operation-metadata':
        target.lexical = object()
    elif defect == 'target-root-mode':
        target.modes['words'] = 'edit'
    elif defect == 'bound-root':
        bound_root(alias)
    else:
        raise ValueError('unknown original forwarding defect')
    return tuple(groups)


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
                capture=False, original_defect=None, profile=SourceProfile.READONLY_BYTES,
                data=None, provider_path=None):
        files = sources(form, family) if files is None else files
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name, text in files.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
            library = CoreLibrary.for_source(provider_path or HERE / 'provider.vive',
                                             deepcopy(helper_tests.interface() if data is None else data), root) if provider else None
            seen = dict(calls=0)
            original = word_forwarding.preflight_word_forwarding

            def preflight(groups):
                groups = tuple(groups)
                if seen['calls'] == 0:
                    seen['original_groups'] = deepcopy(groups)
                    if original_defect is not None:
                        groups = poison_original(groups, original_defect)
                seen['calls'] += 1
                return original(groups)

            def receive(*args, **kwargs):
                if kwargs.get('parsed') is not None:
                    seen.update(parsed=deepcopy(kwargs['parsed']), library=kwargs['library'])
                return Checked(*args, **kwargs)

            with patch('surface.compiler.word_forwarding.preflight_word_forwarding', side_effect=preflight), patch(
                    'surface.compiler.modules.Checked', side_effect=receive):
                value = load(root / 'source.vive', library, source_profile=profile)
            yield (value, root, seen) if capture else value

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
        # Separate compatibility regression; the original eight-method/75-diagnostic
        # forwarding cohort remains unchanged.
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
                    self.assertEqual(value.functions[entry].modes, {'words': 'view'})
                self.assertEqual([token.text for token, _ in value.functions['reordered'].params], ['index', 'words'])
                self.assertEqual([token.text for token, _ in value.functions['at_one'].params], ['words'])
            for family, key in [('provider-free', 'source_only'), ('nominal', 'nominal')]:
                with self.subTest(form=form, family=family), self.checked(form=form, family=family, provider=False) as value:
                    self.assertEqual(value.api('run'), self.apis['control_entries'][key])
                    if family == 'nominal':
                        self.assertEqual(value.functions['run'].modes, {})

    def test_both_emission_routes_keep_whole_root_spans_and_source_maps(self):
        for form in ['alias', 'explicit']:
            with self.checked(form=form) as value:
                for entry in self.apis['entries']:
                    for route in ['inline', 'shared']:
                        with self.subTest(form=form, entry=entry, route=route):
                            core, mapping = (Emitter(value).program_export(entry) if route == 'inline'
                                             else emit_shared(value, entry))
                            self.assertIn(':span', core)
                            self.assertNotIn('span.open ', core)
                            self.assertEqual({row['source'] for row in mapping}, {'source.vive', 'word_forward_library.vive'})
                            self.assertTrue(all(1 <= row['core_line'] <= len(core.splitlines()) for row in mapping))

    def test_static_context_keeps_bound_values_order_modes_and_original_declarations(self):
        with self.checked() as value:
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
                self.assertIsNotNone(value.functions[entry].forwarding)
                self.assertIsNotNone(value.functions[entry].body)
        with self.checked(form='explicit') as value:
            self.assertTrue(all(value.functions[entry].forwarding is None for entry in self.apis['entries']))

    def test_all_fifteen_source_policies_keep_preexecution_diagnostic_forecasts(self):
        policy = {row['id'].split('-', 1)[0] for row in self.refusals['source']}
        self.assertEqual(len(policy), 15)
        self.assertEqual({row['policy_id'] for row in self.actors}, policy)
        self.assertEqual(len({row['id'] for row in self.actors}), len(self.actors))
        for actor in self.actors:
            if actor['id'] == 'R10-unused-window':
                # S-MODULE-009 adopts this exact historical packet separately.
                adoption = json.loads((HERE.parent / 'window-forwarding/ADOPTION.json').read_text())['additional_original']
                self.assertEqual(actor['id'], adoption['actor'])
                with self.checked(files=actor['files'], provider=actor['provider']):
                    pass
                continue
            with self.subTest(actor=actor['id']):
                self.rejected(actor['id'], lambda actor=actor: self.check_rejection(
                    files=actor['files'], provider=actor['provider']), actor['expected_code'])
        self.rejected('raw-profile', lambda: self.check_rejection(profile=SourceProfile.CONTROL))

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

    def test_original_Graph_authority_precedes_alias_expansion_without_loop_or_window(self):
        with self.checked(capture=True) as (value, root, seen):
            self.assertFalse(any(node.kind in ['for', 'byte_window'] for fn in value.functions.values() for node in nodes(fn.body)))
            client = next(group for group in seen['original_groups'] if group.module == 'word_forward_client')
            self.assertIsNone(client.functions['at_index'].body)
            self.assertIsNotNone(client.functions['at_index'].forwarding)
        defects = [(owner, field) for owner in ['client', 'library']
                   for field in ['public', 'imports', 'projections', 'module', 'aliases']]
        defects += ['duplicate-module', 'missing-declared-member', 'missing-target-function',
                    'public-outside-current', 'function-key-name', 'empty-alias', 'unknown-alias',
                    'self-alias', 'duplicate-alias', 'imports-alias-disagreement',
                    'target-not-lexically-public', 'target-prototype', 'target-forwarding-metadata',
                    'target-operation-metadata', 'target-root-mode', 'bound-root']
        for defect in defects:
            with self.subTest(defect=defect):
                self.rejected('original:' + str(defect), lambda defect=defect: self.check_rejection(original_defect=defect))
        # Separately approved post-model control: both missing facts agree, but
        # the retained qualified declaration still requires its imported target.
        self.rejected('post-model:coherent-empty-aliases-imports', lambda: self.check_rejection(
            original_defect='coherent-empty-aliases-imports'))

    def test_current_Linked_partitions_rebuild_without_count_or_window_trigger(self):
        with self.checked(capture=True) as (value, root, seen):
            source = (root / 'source.vive').read_text()
            replay = Checked(source, seen['library'], parsed=deepcopy(seen['parsed']), source_profile=SourceProfile.READONLY_BYTES)
            self.assertEqual(replay.api('reordered'), value.api('reordered'))
            for defect in ['empty', 'missing-module', 'omitted-function', 'omitted-type', 'overlap',
                           'unknown-alias', 'public=None', 'aliases=None', 'projections=None', 'stale-function-name']:
                parsed = deepcopy(seen['parsed'])
                parts = parsed.count_authority
                client = next(index for index, part in enumerate(parts) if part.module == 'word_forward_client')
                library = next(index for index, part in enumerate(parts) if part.module == 'word_forward_library')
                changed = list(parts)
                if defect == 'empty':
                    parsed.count_authority = ()
                elif defect == 'missing-module':
                    parsed.count_authority = (parts[client],)
                elif defect == 'omitted-function':
                    changed[library] = replace(parts[library], functions=parts[library].functions - {'word_forward_library.read_helper'})
                    parsed.count_authority = tuple(changed)
                elif defect == 'omitted-type':
                    changed[library] = replace(parts[library], domains=parts[library].domains - {'word_forward_library.Index'})
                    parsed.count_authority = tuple(changed)
                elif defect == 'overlap':
                    parsed.count_authority = (*parts, parts[library])
                elif defect == 'unknown-alias':
                    changed[client] = replace(parts[client], aliases=(('lib', 'absent'),))
                    parsed.count_authority = tuple(changed)
                elif defect.endswith('=None'):
                    changed[client] = replace(parts[client], **{defect.split('=')[0]: None})
                    parsed.count_authority = tuple(changed)
                else:
                    parsed.functions['word_forward_library.read_helper'].name = 'word_forward_library.stale'
                with self.subTest(defect=defect):
                    self.rejected('partition:' + defect, lambda parsed=parsed: Checked(
                        source, seen['library'], parsed=parsed, source_profile=SourceProfile.READONLY_BYTES))

    def test_retained_forwarding_metadata_rechecks_target_root_order_and_contract(self):
        with self.checked(capture=True) as (value, root, seen):
            source = (root / 'source.vive').read_text()
            defects = ['retarget-private-prototype', 'retarget-other-public', 'target-chain',
                       'hidden-target-despite-public-flag', 'bound-root', 'parameter-order',
                       'canonical-parameter', 'result-contract', 'inherited-root-mode',
                       'target-root-mode', 'target-root-identity', 'changed-bound-literal',
                       'generated-target', 'generated-argument-order']
            for defect in defects:
                parsed = deepcopy(seen['parsed'])
                alias = parsed.functions['at_index']
                target = parsed.functions['word_forward_library.read_helper']
                if defect == 'retarget-private-prototype':
                    alias.forwarding.target = replace(alias.forwarding.target, text='lib.read_at')
                elif defect == 'retarget-other-public':
                    alias.forwarding.target = replace(alias.forwarding.target, text='lib.flag')
                elif defect == 'target-chain':
                    target.forwarding = deepcopy(parsed.functions['at_one'].forwarding)
                elif defect == 'hidden-target-despite-public-flag':
                    parsed.count_authority = tuple(replace(part, public=part.public - {target.name})
                                                   if part.module == 'word_forward_library' else part for part in parsed.count_authority)
                    target.public = True
                elif defect == 'bound-root':
                    bound_root(alias)
                elif defect == 'parameter-order':
                    alias.params.reverse()
                elif defect == 'canonical-parameter':
                    alias.annotations['index'] = 'word_forward_library.Value'
                elif defect == 'result-contract':
                    alias.result = 'Bool'
                elif defect == 'inherited-root-mode':
                    alias.modes['words'] = 'edit'
                elif defect == 'target-root-mode':
                    target.modes['words'] = 'edit'
                elif defect == 'target-root-identity':
                    target.annotations['words'] = 'Bytes'
                elif defect == 'changed-bound-literal':
                    declaration = parsed.functions['at_one'].forwarding
                    formal, literal = declaration.bindings[0]
                    replacement = deepcopy(literal)
                    replacement.value = 0
                    replacement.token = replace(literal.token, text='0')
                    declaration.bindings[0] = (formal, replacement)
                elif defect == 'generated-target':
                    alias.body[0].children[0].value = 'word_forward_library.read_order'
                else:
                    alias.body[0].children[0].children.reverse()
                with self.subTest(defect=defect):
                    self.rejected('retained:' + defect, lambda parsed=parsed: Checked(
                        source, seen['library'], parsed=parsed, source_profile=SourceProfile.READONLY_BYTES))


if __name__ == '__main__':
    unittest.main()
