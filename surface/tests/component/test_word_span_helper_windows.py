"""Frozen helper-window contracts; Source-only checks, runtime gates separate."""
from contextlib import contextmanager
from copy import deepcopy
from dataclasses import replace
import json
import os
from pathlib import Path
import re
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler import readonly_views
from surface.compiler.byte_adapters import ByteAdapters
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Checked, Diagnostic, Emitter, Token
from surface.compiler.modules import Graph, load
from surface.compiler.pattern_bindings import nodes
from surface.compiler.profiles import SourceProfile
from surface.compiler.shared import emit_shared
from surface.tests.component import test_word_span_windows as provider_tests
from surface.tools import context

ROOT = Path(os.environ['VIVE_SOURCE_ROOT']) if 'VIVE_SOURCE_ROOT' in os.environ else Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/libraries/word-spans/helpers'


def interface():
    result = provider_tests.interface()
    result['procedures'] = [proc for proc in result['procedures'] if proc['name'] in ('read_at', 'count_words')]
    return result


class WordSpanHelperWindows(unittest.TestCase):
    setUp = provider_tests.WordSpanWindows.setUp

    @classmethod
    def setUpClass(cls):
        cls.apis = json.loads((HERE / 'APIS.json').read_text())
        cls.adoption = json.loads((HERE / 'ADOPTION.json').read_text())

    @contextmanager
    def checked(self, files=None, *, provider=True, capture=False, linked=False,
                group_defect=None, profile=SourceProfile.READONLY_BYTES):
        files = {'source.vive': (HERE / 'source.vive').read_text()} if files is None else files
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name, text in files.items():
                target = root / name
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(text)
            library = CoreLibrary.for_source(HERE / 'provider.vive', deepcopy(interface()), root) if provider else None
            seen = {}
            original = readonly_views.prepare_word_spans

            def prepare(value, parser, groups):
                groups = tuple(groups)
                seen.update(groups=deepcopy(groups))
                if group_defect is not None:
                    groups = (replace(groups[0], **{group_defect: None}), *groups[1:])
                return original(value, parser, groups)

            def receive(*args, **kwargs):
                if kwargs.get('parsed') is not None:
                    seen.update(parsed=deepcopy(kwargs['parsed']), library=kwargs['library'])
                return Checked(*args, **kwargs)

            with patch('surface.compiler.checking.prepare_word_spans', side_effect=prepare), patch(
                    'surface.compiler.modules.Checked', side_effect=receive):
                if linked:
                    graph = Graph(root / 'source.vive', source_profile=profile)
                    module = graph.read(graph.entry, Token('', 1, 1, graph.entry.name))
                    value = graph.link(module, library)
                else:
                    value = load(root / 'source.vive', library, source_profile=profile)
            yield (value, root, seen) if capture else value

    def test_nine_exact_APIs_and_existing_copyable_input_output_widths(self):
        self.assertEqual(len(self.apis['entries']), 9)
        with self.checked() as value:
            for entry, expected in self.apis['entries'].items():
                with self.subTest(entry=entry):
                    self.assertEqual(value.api(entry), expected)
                    self.assertEqual(value.functions[entry].parameter_types[0].root().name, 'Words')
                    self.assertEqual(value.functions[entry].modes, {'input': 'view'})
            self.assertEqual(value.functions['wide_window'].result.width, 4)
            self.assertEqual(value.functions['wide_window'].parameter_types[3].root().name.width, 4)
            self.assertEqual(value.functions['reuse_parent'].result.width, 3)
            for name in ['read_at', 'count_words']:
                self.assertEqual(value.externals[name].readonly_types, (('words', 'span'),))

    def test_affected_routes_have_retained_frames_and_both_child_cleanup_edges(self):
        with self.checked() as value:
            for entry in set(self.apis['entries']) - {'whole_control'}:
                for route in ['inline', 'shared']:
                    with self.subTest(entry=entry, route=route):
                        core, mapping = (Emitter(value).program_export(entry) if route == 'inline'
                                         else emit_shared(value, entry))
                        frames = re.findall(r'^private proc (surface_span_frame_\w+) in ([^\n]+)\n(.*?)^end$',
                                            core, re.MULTILINE | re.DOTALL)
                        self.assertTrue(frames)
                        self.assertIsNone(re.search(r'^\s*call .*\[', core, re.MULTILINE))
                        for name, header, body in frames:
                            formals, edges = header.split(' ok ', 1)
                            good, bad = edges.split(' err ', 1)
                            names = [formal.split(':')[0] for formal in formals.split()]
                            self.assertNotIn('?', formals)
                            self.assertEqual(good.split(), names)
                            self.assertEqual(bad.split(), names)
                            opening, = [line.split() for line in body.splitlines() if line.strip().startswith('span.open ')]
                            child = opening[1]
                            self.assertEqual(body.count('drop ' + child), 2)
                            self.assertIn('drop ' + child + '\n  return ok', body)
                            self.assertIn('drop ' + child + '\n  return err', body)
                            self.assertNotIn('drop ' + child, body.split(opening[-1] + ':', 1)[1])
                            self.assertFalse(any(line.strip().startswith(('set ', 'eq ', 'le ')) for line in body.splitlines()))
                        self.assertTrue(mapping)
                        self.assertTrue(all(1 <= item['core_line'] <= len(core.splitlines()) for item in mapping))

    def test_context_keeps_nested_parent_and_copyable_helper_signatures(self):
        with self.checked() as value:
            nested = context.describe(value, 'nested', dependencies=True)['functions']
            self.assertEqual(nested['nested_helper']['parameters'],
                             [['words', 'Words', 'view'], ['inner_first', 'Index'], ['inner_last', 'Index'], ['index', 'Index']])
            reuse = context.describe(value, 'reuse_parent', dependencies=True)['functions']
            self.assertEqual(set(reuse), {'reuse_parent', 'choose', 'length', 'count_words'})
            self.assertEqual(reuse['choose']['parameters'][0], ['words', 'Words', 'view'])
            wide = context.describe(value, 'wide_window', dependencies=True)['functions']
            self.assertEqual(wide['echo']['parameters'], [['words', 'Words', 'view'], ['payload', 'Packet']])
            self.assertEqual(wide['echo']['result'], 'Packet')

    def test_exact_historical_adoption_provider_free_helper_and_whole_root(self):
        old = json.loads((HERE.parent / 'source-cases.json').read_text())
        original = next(row for row in old['cases'] if row['id'] == 'window-on-Words')
        self.assertEqual(self.adoption['original_case'], original)
        self.assertEqual(original['candidate'], {'status': 'rejected', 'code': 'S_VIEW'})
        with self.checked(original['files'], provider=False) as value:
            self.assertEqual(value.api('run'), self.apis['control_entries']['historical'])
        with self.checked({'source.vive': (HERE / 'source-only.vive').read_text()}, provider=False) as value:
            self.assertEqual(value.api('run'), self.apis['control_entries']['source_only'])
            core, _ = Emitter(value).program_export('run')
            self.assertIn('span.open ', core)
            self.assertNotIn('import ', core)
        with self.checked() as value:
            for core, _ in [Emitter(value).program_export('whole_control'), emit_shared(value, 'whole_control')]:
                self.assertNotIn('span.open ', core)

    def test_eight_exclusions_and_raw_profile_keep_their_boundaries(self):
        refused = json.loads((HERE / 'REFUSALS.json').read_text())['cases']
        self.assertEqual(len(refused), 8)
        for row in refused:
            files = row.get('files', {'source.vive': row.get('source', '')})
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                with self.checked(files):
                    pass
            self.assertEqual(caught.exception.code, row['expected'])
        with self.assertRaises(Diagnostic):
            with self.checked(profile=SourceProfile.CONTROL):
                pass

    def test_no_count_original_groups_are_checked_at_actual_standalone_boundary(self):
        with self.checked(capture=True) as (value, root, seen):
            self.assertEqual(len(seen['groups']), 1)
            self.assertFalse(any(node.kind == 'for' for fn in value.functions.values() for node in nodes(fn.body)))
        for field in ['public', 'imports', 'projections']:
            with self.subTest(field=field), self.assertRaises(Diagnostic) as caught:
                with self.checked(group_defect=field):
                    pass
            self.assertEqual(caught.exception.code, 'S_VIEW')

    def test_no_count_Linked_authority_rebuilds_current_helper_partitions(self):
        with self.checked(capture=True, linked=True) as (value, root, seen):
            source = (root / 'source.vive').read_text()
            replay = Checked(source, seen['library'], parsed=deepcopy(seen['parsed']),
                             source_profile=SourceProfile.READONLY_BYTES)
            self.assertEqual(replay.api('wide_window'), value.api('wide_window'))
            for defect in ['empty', 'omitted-function', 'overlap', 'unknown-alias-target']:
                parsed = deepcopy(seen['parsed'])
                parts = parsed.count_authority
                if defect == 'empty':
                    parsed.count_authority = ()
                elif defect == 'omitted-function':
                    omitted = next(name for name in parts[0].functions if name.endswith('wide_window'))
                    parsed.count_authority = (replace(parts[0], functions=parts[0].functions - {omitted}),)
                elif defect == 'overlap':
                    parsed.count_authority = (*parts, parts[0])
                else:
                    parsed.count_authority = (replace(parts[0], aliases=(('extra', 'absent'),)),)
                with self.subTest(defect=defect), self.assertRaises(Diagnostic) as caught:
                    Checked(source, seen['library'], parsed=parsed, source_profile=SourceProfile.READONLY_BYTES)
                self.assertEqual(caught.exception.code, 'S_RESOURCE')

    def test_frames_and_provider_adapters_share_names_and_aggregate_limits(self):
        token = Token('helper', 1, 1)
        reserved = {'surface_span_frame_1', 'surface_export', 'surface_fn_1'}
        registry = ByteAdapters(reserved)
        first = registry.bind_frame('callee', ('span', 'word'), 4, token)
        self.assertNotIn(first, reserved)
        self.assertEqual(registry.bind_frame('callee', ('span', 'word'), 4, token), first)
        with self.assertRaises(Diagnostic) as caught:
            registry.bind_frame('too_wide', ('span',), 253, token)
        self.assertEqual(caught.exception.code, 'S_LIMIT')
        plan = CoreLibrary.for_source(HERE / 'provider.vive', interface()).bind_word_span_outcome(
            'read_at', ('words', 'index'), 'words', 1, 0)
        aggregate = ByteAdapters()
        for index in range(127):
            aggregate.bind_frame('callee_' + str(index), ('span',), 1, token)
        aggregate.bind(plan, ('Err', 'Ok'), token, span_window='words')
        with self.assertRaises(Diagnostic) as caught:
            aggregate.bind_frame('overflow', ('span',), 1, token)
        self.assertEqual(caught.exception.code, 'S_LIMIT')
        with self.assertRaises(Diagnostic) as caught:
            aggregate.bind(plan, ('Ok', 'Err'), token, span_window='words')
        self.assertEqual(caught.exception.code, 'S_LIMIT')
        with self.assertRaises(Diagnostic) as caught:
            registry.append(['# existing'] * 8190, [])
        self.assertEqual(caught.exception.code, 'S_LIMIT')


if __name__ == '__main__':
    unittest.main()
