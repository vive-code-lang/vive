"""Independent two-module Words checks; no Core queries or program execution."""
from contextlib import contextmanager
from copy import deepcopy
from dataclasses import replace
import importlib.util
import gzip
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler import readonly_views
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.pattern_bindings import nodes
from surface.compiler.profiles import SourceProfile
from surface.compiler.shared import emit_shared
from surface.tests.component import test_word_span_helper_windows as helper_tests
from surface.tests.component import test_word_span_source as legacy_tests
from surface.tools import context

ROOT = Path(os.environ['VIVE_SOURCE_ROOT']) if 'VIVE_SOURCE_ROOT' in os.environ else Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/libraries/word-spans/modules'


def sources(names=None):
    return {name: (HERE / name).read_text() for name in names or ['source.vive', 'word_library.vive']}


def poison_original(groups, defect):
    groups = list(deepcopy(groups))
    client = next(index for index, group in enumerate(groups) if group.module == 'word_client')
    library = next(index for index, group in enumerate(groups) if group.module == 'word_library')
    target, field = defect if isinstance(defect, tuple) else (None, None)
    if field:
        index = client if target == 'client' else library
        groups[index] = replace(groups[index], **{field: None})
    elif defect == 'missing-module':
        groups[library] = replace(groups[library], module=None)
    elif defect == 'duplicate-module':
        groups[library] = replace(groups[library], module='word_client')
    elif defect == 'public-outside-declarations':
        groups[client] = replace(groups[client], public=groups[client].public | {'absent'})
    elif defect == 'function-key-name':
        group = groups[client]
        next(iter(group.functions.values())).name += '_stale'
    elif defect in ['unknown-alias', 'self-alias', 'duplicate-alias', 'malformed-alias']:
        aliases = {'unknown-alias': (('lib', 'absent'),),
                   'self-alias': (('lib', 'word_client'),),
                   'duplicate-alias': (('lib', 'word_library'), ('lib', 'word_library')),
                   'malformed-alias': (('lib',),)}[defect]
        groups[client] = replace(groups[client], aliases=aliases)
    elif defect == 'imports-alias-disagreement':
        groups[client] = replace(groups[client], imports=frozenset({'lib', 'extra'}))
    elif defect in ['no-library-public-view', 'no-client-public-view']:
        index = library if defect == 'no-library-public-view' else client
        group = groups[index]
        views = {name for name, fn in group.functions.items() if 'Words' in fn.annotations.values()}
        groups[index] = replace(group, public=group.public - views)
    else:
        raise ValueError('unknown original-authority defect')
    return tuple(groups)


class WordSpanModules(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = json.loads((HERE / 'CASES.json').read_text())
        cls.apis = json.loads((HERE / 'APIS.json').read_text())
        cls.refusals = json.loads((HERE / 'REFUSALS.json').read_text())
        spec = importlib.util.spec_from_file_location('word_module_negative_actors', HERE / 'negative_actors.py')
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        cls.actors = module.actors()

    def setUp(self):
        for target in ['subprocess.Popen', 'surface.compiler.core_interface.query',
                       'surface.compiler.core_interface.read_projection']:
            guard = patch(target, side_effect=AssertionError('Source-only gate attempted a process/Core query'))
            guard.start()
            self.addCleanup(guard.stop)

    @contextmanager
    def checked(self, files=None, *, provider=True, entry_source='source.vive', capture=False,
                original_defect=None, profile=SourceProfile.READONLY_BYTES, legacy_provider=False):
        files = sources() if files is None else files
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name, text in files.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
            path = HERE.parent / 'provider.vive' if legacy_provider else HERE / 'provider.vive'
            data = legacy_tests.INTERFACE if legacy_provider else helper_tests.interface()
            library = CoreLibrary.for_source(path, deepcopy(data), root) if provider else None
            seen = dict(preflight_calls=0)
            original = readonly_views.preflight_word_windows

            def preflight(groups):
                groups = tuple(groups)
                if seen['preflight_calls'] == 0:
                    seen['original_groups'] = deepcopy(groups)
                    if original_defect is not None:
                        groups = poison_original(groups, original_defect)
                seen['preflight_calls'] += 1
                return original(groups)

            def receive(*args, **kwargs):
                if kwargs.get('parsed') is not None:
                    seen.update(parsed=deepcopy(kwargs['parsed']), library=kwargs['library'])
                return Checked(*args, **kwargs)

            with patch('surface.compiler.readonly_views.preflight_word_windows', side_effect=preflight), patch(
                    'surface.compiler.modules.Checked', side_effect=receive):
                value = load(root / entry_source, library, source_profile=profile)
            yield (value, root, seen) if capture else value

    def test_exact_eight_client_APIs_and_canonical_public_visibility(self):
        self.assertEqual(len(self.apis['entries']), 8)
        self.assertEqual(self.cases['normal_rows'], 9)
        self.assertEqual(self.cases['numerical_holdouts_added'], 0)
        self.assertEqual((HERE / 'provider.vive').read_bytes(), (HERE.parent / 'helpers/provider.vive').read_bytes())
        with self.checked() as value:
            self.assertEqual(set(value.api()['functions']), set(self.apis['entries']))
            for entry, expected in self.apis['entries'].items():
                with self.subTest(entry=entry):
                    self.assertEqual(value.api(entry), expected)
                    self.assertEqual(value.functions[entry].modes, {'input': 'view'})
            self.assertEqual(set(value.module_sources), {'source.vive', 'word_library.vive'})
            for name in ['word_library.read_private', 'word_library.read_at', 'word_library.count_words']:
                self.assertNotIn(name, value.api()['functions'])

    def test_both_routes_keep_real_spans_and_exact_two_module_source_maps(self):
        with self.checked() as value:
            for entry in self.apis['entries']:
                for route in ['inline', 'shared']:
                    with self.subTest(entry=entry, route=route):
                        core, mapping = (Emitter(value).program_export(entry) if route == 'inline'
                                         else emit_shared(value, entry))
                        self.assertIn(':span', core)
                        self.assertNotIn(':bytes', core)
                        self.assertNotIn(':mutbytes', core)
                        self.assertIsNone(re.search(r'^\s*call .*\[', core, re.MULTILINE))
                        self.assertEqual({item['source'] for item in mapping}, {'source.vive', 'word_library.vive'})
                        self.assertTrue(all(1 <= item['core_line'] <= len(core.splitlines()) for item in mapping))
                        if entry == 'whole_control':
                            self.assertNotIn('span.open ', core)
                        else:
                            self.assertIn('span.open ', core)

    def test_nested_provider_and_parent_reuse_contexts_keep_exact_view_roles(self):
        with self.checked() as value:
            nested = context.describe(value, 'nested', dependencies=True)['functions']
            self.assertEqual(set(nested), {'nested', 'word_library.nested_helper',
                                           'word_library.read_private', 'word_library.read_at'})
            self.assertEqual(nested['word_library.nested_helper']['parameters'],
                             [['words', 'Words', 'view'], ['inner_first', 'word_library.Index'],
                              ['inner_last', 'word_library.Index'], ['index', 'word_library.Index']])
            provider = context.describe(value, 'provider_window', dependencies=True)['functions']
            self.assertEqual(set(provider), {'provider_window', 'word_library.read_provider', 'word_library.read_at'})
            self.assertEqual(provider['word_library.read_at']['parameters'][0], ['words', 'Words', 'view'])
            self.assertEqual(value.externals['word_library.read_at'].readonly_types, (('words', 'span'),))
            reuse = context.describe(value, 'reuse_parent', dependencies=True)['functions']
            self.assertEqual(set(reuse), {'reuse_parent', 'word_library.choose',
                                          'word_library.length', 'word_library.count_words'})
            self.assertEqual(reuse['word_library.length']['result'], 'word_library.Index')

    def test_provider_free_nominal_and_old_whole_root_imports_keep_APIs(self):
        files = sources(self.cases['source_files']['source_only'])
        with self.checked(files, provider=False, entry_source='source-only/source.vive') as value:
            self.assertEqual(value.api('run'), self.apis['control_entries']['source_only'])
            for core, mapping in [Emitter(value).program_export('run'), emit_shared(value, 'run')]:
                self.assertIn('span.open ', core)
                self.assertNotIn('import ', core)
                self.assertEqual({item['source'] for item in mapping}, {'source.vive', 'word_only_library.vive'})
        old = json.loads((HERE.parent / 'source-cases.json').read_text())
        by_id = {case['id']: case for case in old['cases']}
        for control in self.cases['nominal_controls']:
            case = by_id[control['reuse']['id']]
            with self.subTest(control=control['id']), self.checked(case['files'], provider=False) as value:
                self.assertEqual(value.api(control['entry']), self.apis['control_entries'][control['id']])
        # Existing whole-root API receipts were qualified before this module slice;
        # the earlier pre-Words baseline intentionally had no API for these cases.
        historical = json.loads(gzip.decompress((ROOT / 'docs/research/results/readonly-word-spans/source-candidate.json.gz').read_bytes()))
        baseline = {row['id']: row for row in historical['cases']}
        for id in ['imported-whole-root-helper', 'imported-retry-helper', 'provider-free-import']:
            case = by_id[id]
            with self.subTest(control=id), self.checked(case['files'], provider=case['provider'], legacy_provider=True) as value:
                self.assertEqual(value.api(case['entry']), baseline[id]['api'])

    def test_Root_actors_cover_all_frozen_source_policies_and_raw_refusal(self):
        policies = {row['id'].split('-', 1)[0]: row for row in self.refusals['source']}
        self.assertEqual(len(policies), 16)
        self.assertEqual({actor['policy_id'] for actor in self.actors}, set(policies))
        self.assertEqual(len({actor['id'] for actor in self.actors}), len(self.actors))
        for actor in self.actors:
            self.assertEqual(actor['expected_code'], policies[actor['policy_id']]['proposed_code'])
            if actor['policy_id'] == 'F13':
                # S-MODULE-009 adopts this exact old actor separately from its
                # unchanged historical packet and refusal receipts.
                adoption = json.loads((HERE.parent / 'window-forwarding/ADOPTION.json').read_text())
                self.assertEqual(actor['id'], adoption['original']['actor'])
                with self.checked(actor['files'], provider=actor['provider']) as value:
                    self.assertIn(adoption['selected_entry'], value.functions)
                continue
            with self.subTest(actor=actor['id']), self.assertRaises(Diagnostic) as caught:
                with self.checked(actor['files'], provider=actor['provider']):
                    pass
            self.assertEqual(caught.exception.code, actor['expected_code'])
        with self.assertRaises(Diagnostic):
            with self.checked(profile=SourceProfile.CONTROL):
                pass

    def test_exact_legacy_F07_nonqualifying_import_stays_refused(self):
        reference = self.refusals['retained_legacy']
        packet = json.loads((HERE / reference['path']).read_text())
        original = next(row for row in packet['cases'] if row['id'] == reference['id'])
        earlier = json.loads((HERE.parent / 'windows/REFUSALS.json').read_text())
        earlier = next(row for row in earlier['cases'] if row['id'] == reference['id'])
        self.assertEqual(original['files'], earlier['files'])
        self.assertEqual(original['expected'], earlier['expected'])
        with self.assertRaises(Diagnostic) as caught:
            with self.checked(original['files']):
                pass
        self.assertEqual(caught.exception.code, original['expected'])

    def test_no_count_original_Graph_authority_is_checked_before_linking(self):
        with self.checked(capture=True) as (value, root, seen):
            self.assertFalse(any(node.kind == 'for' for fn in value.functions.values() for node in nodes(fn.body)))
            self.assertEqual({group.module for group in seen['original_groups']}, {'word_client', 'word_library'})
            self.assertTrue(all('.' not in name for group in seen['original_groups'] for name in group.functions))
        defects = [(target, field) for target in ['client', 'library']
                   for field in ['public', 'imports', 'projections']]
        defects += ['missing-module', 'duplicate-module', 'public-outside-declarations',
                    'function-key-name', 'unknown-alias', 'self-alias', 'duplicate-alias',
                    'malformed-alias', 'imports-alias-disagreement',
                    'no-library-public-view', 'no-client-public-view']
        for defect in defects:
            with self.subTest(defect=defect), self.assertRaises(Diagnostic) as caught:
                with self.checked(original_defect=defect):
                    pass
            self.assertEqual(caught.exception.code, self.refusals['original_authority']['proposed_code'])

    def test_no_count_current_Linked_partitions_rebuild_all_declarations(self):
        with self.checked(capture=True) as (value, root, seen):
            source = (root / 'source.vive').read_text()
            replay = Checked(source, seen['library'], parsed=deepcopy(seen['parsed']),
                             source_profile=SourceProfile.READONLY_BYTES)
            self.assertEqual(replay.api('nested'), value.api('nested'))
            defects = ['empty', 'missing-module', 'omitted-function', 'omitted-type', 'overlap',
                       'unknown-alias', 'public=None', 'aliases=None', 'projections=None', 'stale-function-name']
            for defect in defects:
                parsed = deepcopy(seen['parsed'])
                parts = parsed.count_authority
                client = next(index for index, part in enumerate(parts) if part.module == 'word_client')
                library = next(index for index, part in enumerate(parts) if part.module == 'word_library')
                changed = list(parts)
                if defect == 'empty':
                    parsed.count_authority = ()
                elif defect == 'missing-module':
                    parsed.count_authority = (parts[client],)
                elif defect == 'omitted-function':
                    changed[library] = replace(parts[library], functions=parts[library].functions - {'word_library.read_helper'})
                    parsed.count_authority = tuple(changed)
                elif defect == 'omitted-type':
                    changed[library] = replace(parts[library], domains=parts[library].domains - {'word_library.Index'})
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
                    parsed.functions['word_library.read_helper'].name = 'word_library.stale'
                with self.subTest(defect=defect), self.assertRaises(Diagnostic) as caught:
                    Checked(source, seen['library'], parsed=parsed, source_profile=SourceProfile.READONLY_BYTES)
                self.assertEqual(caught.exception.code, self.refusals['linked_authority']['proposed_code'])


if __name__ == '__main__':
    unittest.main()
