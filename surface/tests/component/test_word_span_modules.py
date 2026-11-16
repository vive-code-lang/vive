"""Independent two-module Words checks; no Core queries or program execution."""
from contextlib import contextmanager
from copy import deepcopy
import importlib.util
import gzip
import json
import os
from pathlib import Path
import re
import tempfile
import unittest
from unittest.mock import patch

from surface.tests.native import Diagnostic, Provider, export, load, request
from surface.tests.component import test_word_span_helper_windows as helper_tests
from surface.tests.component import test_word_span_source as legacy_tests
from surface.tools import context

ROOT = Path(os.environ['VIVE_SOURCE_ROOT']) if 'VIVE_SOURCE_ROOT' in os.environ else Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/libraries/word-spans/modules'


def sources(names=None):
    return {name: (HERE / name).read_text() for name in names or ['source.vive', 'word_library.vive']}


def edited(files, name, before, after):
    """Change one authored token sequence without changing the frozen inputs."""
    if before not in files[name]:
        raise ValueError(f'missing source anchor in {name}: {before!r}')
    return {**files, name: files[name].replace(before, after, 1)}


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
        for target in ['surface.tools.core_interface.query',
                       'surface.tools.core_interface.read_projection']:
            guard = patch(target, side_effect=AssertionError('Source-only gate attempted a process/Core query'))
            guard.start()
            self.addCleanup(guard.stop)

    @contextmanager
    def checked(self, files=None, *, provider=True, entry_source='source.vive',
                profile='readonly-bytes', legacy_provider=False):
        files = sources() if files is None else files
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name, text in files.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
            path = HERE.parent / 'provider.vive' if legacy_provider else HERE / 'provider.vive'
            data = legacy_tests.INTERFACE if legacy_provider else helper_tests.interface()
            library = Provider.for_source(path, deepcopy(data), root) if provider else None
            yield load(root / entry_source, library, source_profile=profile)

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
                    self.assertEqual(value.functions[entry]['access'], {'input': 'view'})
            graph = request('authoring-graph', **value.fields)
            self.assertEqual({row['logical'] for row in graph['files']}, {'source.vive', 'word_library.vive'})
            for name in ['word_library.read_private', 'word_library.read_at', 'word_library.count_words']:
                self.assertNotIn(name, value.api()['functions'])

    def test_both_routes_keep_real_spans_and_exact_two_module_source_maps(self):
        with self.checked() as value:
            for entry in self.apis['entries']:
                for route in ['inline', 'shared']:
                    with self.subTest(entry=entry, route=route):
                        core, mapping = export(value, entry, calls=route)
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
            self.assertEqual(value.functions['word_library.read_at']['access'], {'words': 'view'})
            core, _ = export(value, 'provider_window')
            self.assertIn(':span', core)
            self.assertRegex(core, r'(?m)^\s*call read_at ')
            reuse = context.describe(value, 'reuse_parent', dependencies=True)['functions']
            self.assertEqual(set(reuse), {'reuse_parent', 'word_library.choose',
                                          'word_library.length', 'word_library.count_words'})
            self.assertEqual(reuse['word_library.length']['result'], 'word_library.Index')

    def test_provider_free_nominal_and_old_whole_root_imports_keep_APIs(self):
        files = sources(self.cases['source_files']['source_only'])
        with self.checked(files, provider=False, entry_source='source-only/source.vive') as value:
            self.assertEqual(value.api('run'), self.apis['control_entries']['source_only'])
            for core, mapping in [export(value, 'run'), export(value, 'run', calls='shared')]:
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
            if actor['id'] in {'F09-unused-Bytes', 'F12-multiple-roots'}:
                with self.checked(actor['files'], provider=actor['provider']): pass
                continue
            with self.subTest(actor=actor['id']), self.assertRaises(Diagnostic) as caught:
                with self.checked(actor['files'], provider=actor['provider']):
                    pass
            self.assertEqual(caught.exception.code, actor['expected_code'])
        with self.assertRaises(Diagnostic):
            with self.checked(profile='control'):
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

    def test_word_module_edges_visibility_and_projections_are_read_from_source(self):
        files = sources()
        client, library = 'source.vive', 'word_library.vive'
        imported = 'import word_library as lib;'
        changes = [
            (client, 'module word_client;', '', 'S_SYNTAX'),
            (library, 'module word_library;', 'module word_client;', 'S_IMPORT'),
            (client, imported, '', None),
            (client, imported, 'import absent as lib;', 'S_IMPORT'),
            (client, imported, 'import word_library as stale;', None),
            (client, imported, imported + imported, 'S_IMPORT'),
            (client, imported, 'import word_library as ;', 'S_SYNTAX'),
            (library, 'module word_library;', 'module word_library; import word_library;', 'S_IMPORT'),
            (library, 'pub read_helper(', 'read_helper(', 'S_VISIBILITY'),
            (client, 'lib.read_helper(', 'lib.ghost(', 'S_VISIBILITY'),
        ]
        for name, before, after, code in changes:
            with self.subTest(file=name, edit=after), self.assertRaises(Diagnostic) as caught:
                with self.checked(edited(files, name, before, after)):
                    pass
            if code:
                self.assertEqual(caught.exception.code, code)
        for name in (client, library):
            with self.subTest(projection=name), self.assertRaises(Diagnostic):
                with self.checked({**files, name: files[name] + '\ncore {missing}->Bool;'}):
                    pass
        # Removing all exports on either side changes the graph's actual authority.
        for name in (client, library):
            with self.subTest(private=name), self.assertRaises(Diagnostic):
                with self.checked({**files, name: files[name].replace('pub ', '')}) as value:
                    value.api('read_window')

    def test_replay_reloads_all_module_members(self):
        files = sources()
        library = 'word_library.vive'
        with self.checked(files) as program:
            before = program.api('nested')
            self.assertEqual(request('api', **program.fields, files=files, entry='nested'), before)
            changes = [
                ('empty client', {**files, 'source.vive': 'module word_client;'}),
                ('missing library', {**files, library: ''}),
                ('omitted public helper', edited(files, library, 'pub read_helper(', 'pub previous_helper(')),
                ('omitted type', edited(files, library, 'pub domain Index=', 'pub domain PreviousIndex=')),
                ('duplicate member', {**files, library: files[library] + '\npub domain Index=0..7;'}),
                ('unknown qualifier', edited(files, 'source.vive', 'import word_library as lib;', 'import word_library as other;')),
                ('private type', edited(files, library, 'pub domain Value=', 'domain Value=')),
                ('new projection', {**files, library: files[library] + '\ncore {missing}->Bool;'}),
                ('stale member', edited(files, 'source.vive', 'lib.nested_helper(', 'lib.earlier_helper(')),
            ]
            for label, modified in changes:
                with self.subTest(change=label), self.assertRaises(Diagnostic):
                    request('emit-core-export', **program.fields, files=modified, entry='nested')


if __name__ == '__main__':
    unittest.main()
