"""Independent provider-only Words-window Source gates; Core/runtime separate."""
from contextlib import contextmanager
from copy import deepcopy
from dataclasses import replace
import json
from pathlib import Path
import re
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler import readonly_views
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Checked, Diagnostic, Emitter, Token
from surface.compiler.modules import Graph, load
from surface.compiler.pattern_bindings import nodes
from surface.compiler.profiles import SourceProfile
from surface.compiler.shared import emit_shared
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
        original = subprocess.Popen

        def guarded(argv, *args, **kwargs):
            if argv != ['git', 'hash-object', '--no-filters', '--stdin']:
                raise AssertionError('Source-only gate attempted a non-Git process')
            return original(argv, *args, **kwargs)

        guard = patch.object(subprocess, 'Popen', side_effect=guarded)
        guard.start()
        self.addCleanup(guard.stop)
        guard = patch('surface.compiler.core_interface.read_projection',
                      side_effect=AssertionError('Source-only gate attempted a provider query'))
        guard.start()
        self.addCleanup(guard.stop)

    @contextmanager
    def checked(self, files=None, *, data=None, profile=SourceProfile.READONLY_BYTES,
                provider=True, capture=False, linked=False, group_defect=None):
        files = {'source.vive': (HERE / 'source.vive').read_text()} if files is None else files
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name, text in files.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
            library = CoreLibrary.for_source(HERE / 'provider.vive',
                                             deepcopy(interface() if data is None else data), root) if provider else None
            seen = {}
            original_prepare = readonly_views.prepare_word_spans

            def prepare(value, parser, groups):
                groups = tuple(groups)
                seen.update(parser=deepcopy(parser), groups=deepcopy(groups))
                if group_defect is not None:
                    groups = (replace(groups[0], **{group_defect: None}), *groups[1:])
                return original_prepare(value, parser, groups)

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

    def test_eight_independent_APIs_and_exact_incoming_root_types(self):
        self.assertEqual(len(self.apis), 8)
        with self.checked() as value:
            for entry, expected in self.apis.items():
                with self.subTest(entry=entry):
                    self.assertEqual(value.api(entry), expected)
                    self.assertEqual(value.functions[entry].modes, {'input': 'view'})
                    self.assertEqual(value.functions[entry].parameter_types[0].root().name, 'Words')
            windows = [node for fn in value.functions.values() for node in nodes(fn.body)
                       if node.kind == 'byte_window']
            self.assertTrue(windows)
            for window in windows:
                self.assertEqual(window.type.root().name, 'Words')
                self.assertEqual(window.binding.type.root().name, 'Words')
                self.assertEqual(window.children[0].kind, 'name')

    def test_both_emission_routes_use_real_span_children_and_valid_maps(self):
        with self.checked() as value:
            for entry in ['read_window', 'error_window', 'reuse_parent', 'ordered', 'extreme']:
                for strategy in ['inline', 'shared']:
                    with self.subTest(entry=entry, strategy=strategy):
                        core, mapping = (Emitter(value).program_export(entry) if strategy == 'inline'
                                         else emit_shared(value, entry))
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
                self.assertEqual(value.externals[name].readonly_types, (('words', 'span'),))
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
                for core, _ in [Emitter(value).program_export(entry), emit_shared(value, entry)]:
                    self.assertNotIn('span.open ', core)
            description = context.describe(value, 'helper_control', dependencies=True)
            self.assertEqual(set(description['functions']), {'helper_control', 'keep', 'read_at'})
            self.assertEqual(description['functions']['keep']['parameters'][0], ['words', 'Words', 'view'])

    def test_profile_and_missing_provider_cannot_grant_window_admission(self):
        for options in [dict(profile=SourceProfile.CONTROL), dict(provider=False)]:
            with self.subTest(options=options), self.assertRaises(Diagnostic):
                with self.checked(**options):
                    pass

    def test_no_count_original_groups_require_complete_standalone_metadata(self):
        with self.checked(capture=True) as (value, root, seen):
            self.assertFalse(any(node.kind == 'for' for fn in value.functions.values() for node in nodes(fn.body)))
            groups = seen['groups']
            self.assertEqual(len(groups), 1)
        for field in ['public', 'imports', 'projections']:
            with self.subTest(field=field), self.assertRaises(Diagnostic) as caught:
                # Poison the groups at the real Checked._prepare binding during
                # a fresh standalone load, rather than calling the helper alone.
                with self.checked(group_defect=field):
                    pass
            self.assertEqual(caught.exception.code, 'S_VIEW')

    def test_no_count_Linked_partitions_recheck_current_declarations(self):
        with self.checked(capture=True, linked=True) as (value, root, seen):
            source = (root / 'source.vive').read_text()
            self.assertFalse(any(node.kind == 'for' for fn in value.functions.values() for node in nodes(fn.body)))
            replay = Checked(source, seen['library'], parsed=deepcopy(seen['parsed']),
                             source_profile=SourceProfile.READONLY_BYTES)
            self.assertEqual(replay.api('read_window'), value.api('read_window'))
            for defect in ['empty', 'omitted-function', 'overlap', 'unknown-alias-target']:
                parsed = deepcopy(seen['parsed'])
                parts = parsed.count_authority
                if defect == 'empty':
                    parsed.count_authority = ()
                elif defect == 'omitted-function':
                    omitted = next(name for name in parts[0].functions if name.endswith('read_window'))
                    parsed.count_authority = (replace(parts[0], functions=parts[0].functions - {omitted}),)
                elif defect == 'overlap':
                    parsed.count_authority = (*parts, parts[0])
                else:
                    parsed.count_authority = (replace(parts[0], aliases=(('extra', 'absent'),)),)
                with self.subTest(defect=defect), self.assertRaises(Diagnostic) as caught:
                    Checked(source, seen['library'], parsed=parsed,
                            source_profile=SourceProfile.READONLY_BYTES)
                self.assertEqual(caught.exception.code, 'S_RESOURCE')


if __name__ == '__main__':
    unittest.main()
