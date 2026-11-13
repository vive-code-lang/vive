"""Independent two-module byte contracts; no Core queries or program execution."""
from contextlib import contextmanager
from copy import deepcopy
from dataclasses import replace
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler import byte_calls, count_iteration as counts
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Checked, Diagnostic, Emitter, Token
from surface.compiler.modules import Graph, load
from surface.compiler.profiles import SourceProfile
from surface.compiler.shared import emit_shared
from surface.tests.component.test_byte_reborrows import interface, readonly_boundary
from surface.tools import context

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/libraries/mutable-byte-modules'


def sources(packet, refusal=None, accepted=None):
    files = {name: (HERE / path).read_text()
             for name, path in packet['accepted'][0]['files'].items()}
    if accepted:
        for name, text in accepted['append'].items():
            files[name] += text
    if refusal:
        name = refusal['file']
        text = files[name]
        for before, after in refusal.get('replace_once', []):
            if text.count(before) != 1:
                raise ValueError('nonunique frozen edit: ' + before)
            text = text.replace(before, after, 1)
        files[name] = refusal.get('replacement_source', text) + refusal.get('append', '')
        files.update(refusal.get('extra_files', {}))
    return files


class MutableByteModules(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = json.loads((HERE / 'CASES.json').read_text())

    def setUp(self):
        original = subprocess.Popen
        def guarded(argv, *args, **kwargs):
            if argv != ['git', 'hash-object', '--no-filters', '--stdin']:
                raise AssertionError('Source-only non-Git process')
            return original(argv, *args, **kwargs)
        guard = patch.object(subprocess, 'Popen', side_effect=guarded)
        guard.start(); self.addCleanup(guard.stop)
        guard = patch('surface.compiler.core_interface.read_projection',
                      side_effect=AssertionError('Source-only provider query'))
        guard.start(); self.addCleanup(guard.stop)

    @contextmanager
    def checked(self, files=None, *, profile=None, provider=True, capture=False):
        files = sources(self.cases) if files is None else files
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name, text in files.items():
                path = root / name; path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
            library = CoreLibrary.for_source(HERE / 'provider.vive', deepcopy(interface()), root) if provider else None
            options = {} if profile is None else dict(source_profile=profile)
            if capture:
                seen = {}
                def receiver(*args, **kwargs):
                    seen['parsed'] = deepcopy(kwargs['parsed'])
                    seen['library'] = args[1] if len(args) > 1 else kwargs.get('library')
                    return Checked(*args, **kwargs)
                with patch('surface.compiler.modules.Checked', side_effect=receiver):
                    value = load(root / 'source.vive', library, **options)
                yield value, seen['parsed'], seen['library']
            else:
                yield load(root / 'source.vive', library, **options)

    def emit(self, value, entry, style):
        return Emitter(value).program_export(entry) if style == 'inline' else emit_shared(value, entry)

    def test_exact_reuse_preserves_twelve_effect_rows_and_named_Result_tags(self):
        old = ROOT / 'surface/tests/libraries/byte-reborrows'
        self.assertEqual((HERE / 'byte_reborrow.vive').read_bytes(), (old / 'candidate.vive').read_bytes())
        self.assertEqual((HERE / 'provider.vive').read_bytes(), (old / 'provider.vive').read_bytes())
        historical = json.loads((old / 'CASES.json').read_text())
        reused = self.cases['exact_reuse']['runtime']
        self.assertEqual(reused['original_rows'], historical['original_rows'])
        self.assertEqual(reused['native_only'], historical['native_only'])
        self.assertEqual(len(reused['original_rows']), 12)
        self.assertIn('not new independent', reused['classification'])
        self.assertFalse(any('for ' in value for value in sources(self.cases).values()))

    def test_canonical_public_APIs_and_private_provider_names(self):
        with self.checked() as value:
            for name, expected in self.cases['api_literals'].items():
                with self.subTest(entry=name):
                    self.assertEqual(value.api(name), expected)
            self.assertEqual(set(value.api()['functions']), set(self.cases['api_literals']))
            self.assertEqual(set(value.module_sources), {'source.vive', 'byte_reborrow.vive'})
            self.assertNotIn('byte_reborrow.read_value', value.api()['functions'])
            self.assertNotIn('byte_reborrow.observe', value.api()['functions'])

    def test_both_routes_preserve_actual_readonly_boundaries_and_source_roles(self):
        with self.checked() as value:
            for entry in self.cases['accepted'][0]['entries']:
                for style in ['inline', 'shared']:
                    with self.subTest(entry=entry, style=style):
                        core, mapping = self.emit(value, entry, style)
                        self.assertTrue(mapping)
                        self.assertEqual({row['source'] for row in mapping}, {'source.vive', 'byte_reborrow.vive'})
                        self.assertTrue(all(1 <= row['core_line'] <= len(core.splitlines()) for row in mapping))
                        self.assertIn(':mutbytes', core)
                        readonly_boundary(self, core, 'first' if entry == 'nullary' else 'observe')

    def test_Source_only_qualified_view_helper_and_reborrow_context(self):
        row = self.cases['source_only_accepted'][0]
        with self.checked(sources(self.cases, accepted=row)) as value:
            for entry, expected in row['api_literals'].items():
                self.assertEqual(value.api(entry), expected)
                for style in ['inline', 'shared']:
                    core, mapping = self.emit(value, entry, style)
                    readonly_boundary(self, core, 'observe'); self.assertTrue(mapping)
            view = context.describe(value, 'sampled', dependencies=True)
            functions = view['functions']
            self.assertEqual(functions['sampled']['parameters'], [['input', 'Bytes', 'edit']])
            self.assertEqual(functions['byte_reborrow.sample']['parameters'], [['input', 'Bytes', 'view']])
            self.assertEqual(functions['byte_reborrow.read_value']['parameters'], [['input', 'Bytes', 'view']])
            self.assertEqual(functions['byte_reborrow.observe']['parameters'], [['input', 'Bytes', 'view']])
            self.assertEqual(view['domains']['byte_reborrow.Byte'], [0, 255])
            self.assertIsInstance(json.dumps(view), str)

    def test_twelve_exact_visibility_nominal_access_and_complete_graph_refusals(self):
        self.assertEqual(len(self.cases['refused']), 12)
        for row in self.cases['refused']:
            with self.subTest(case=row['id']):
                if row['id'] == 'N10-unused-static-forwarding':
                    adoption = json.loads((ROOT / 'surface/tests/libraries/mutable-byte-forwarding/ADOPTION.json').read_text())['cases'][0]
                    files = sources(self.cases, refusal=row)
                    self.assertEqual(files['source.vive'], adoption['source'])
                    self.assertEqual(row['proposed_code'], adoption['historical_code'])
                    with self.checked(files) as value:
                        api = value.api('forwarded')
                        self.assertEqual(api['profile'], 'scalar-0-mutable-bytes')
                        self.assertEqual(api['functions']['forwarded']['access'], {'input': 'edit'})
                        self.assertEqual(api['functions']['forwarded']['parameters'],
                                         self.cases['api_literals']['whole']['functions']['whole']['parameters'])
                else:
                    with self.assertRaises(Diagnostic) as caught:
                        with self.checked(sources(self.cases, refusal=row)):
                            pass
                    self.assertEqual(caught.exception.code, row['proposed_code'])

    def test_raw_profile_and_missing_provider_do_not_grant_authority(self):
        for row in self.cases['profile_refusals']:
            options = dict(profile=SourceProfile.CONTROL) if row.get('profile') == 'CONTROL' else dict(provider=False)
            with self.subTest(case=row['id']):
                with self.assertRaises(Diagnostic) as caught:
                    with self.checked(**options):
                        pass
                self.assertEqual(caught.exception.code, row['proposed_code'])

    def test_no_count_original_graph_requires_complete_current_facts(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name, text in sources(self.cases).items():
                (root / name).write_text(text)
            graph = Graph(root / 'source.vive', source_profile=SourceProfile.READONLY_BYTES)
            graph.read(graph.entry, Token('', 1, 1, graph.entry.name))
            groups = tuple(counts.parsed_group(m.functions, m.domains, m.parser, module=m.name,
                aliases=tuple((alias, child.name) for alias, child in m.imports.items()))
                for m in graph.modules.values())
            modules = tuple((m.functions, m.parser, m.domains) for m in graph.modules.values())
            self.assertIsNone(byte_calls.preflight(modules, SourceProfile.READONLY_BYTES, groups=groups))
            for field in ['public', 'imports', 'projections']:
                wrong = (replace(groups[0], **{field: None}), *groups[1:])
                with self.subTest(field=field):
                    with self.assertRaises(Diagnostic) as caught:
                        byte_calls.preflight(modules, SourceProfile.READONLY_BYTES, groups=wrong)
                    self.assertEqual(caught.exception.code, self.cases['authority']['original_missing_field_code'])

    def test_no_count_Linked_authority_replays_actual_library_and_refuses_bad_partitions(self):
        with self.checked(capture=True) as (value, parsed, library):
            replay = Checked(sources(self.cases)['source.vive'], library, parsed=deepcopy(parsed),
                             source_profile=SourceProfile.READONLY_BYTES)
            self.assertEqual(replay.api('whole'), value.api('whole'))
        for defect in self.cases['authority']['variants']:
            with self.subTest(defect=defect), self.checked(capture=True) as (value, parsed, library):
                parts = parsed.count_authority
                if defect == 'empty': parsed.count_authority = ()
                elif defect == 'missing-module': parsed.count_authority = parts[:1]
                elif defect == 'omitted-function':
                    parsed.count_authority = tuple(replace(part,
                        functions=part.functions - {'byte_reborrow.read_value'}) for part in parts)
                elif defect == 'overlap': parsed.count_authority = (*parts, parts[-1])
                else:
                    first, *rest = parts
                    parsed.count_authority = (replace(first, aliases=(('policy', 'absent'),)), *rest)
                with self.assertRaises(Diagnostic) as caught:
                    Checked(sources(self.cases)['source.vive'], library, parsed=parsed,
                            source_profile=SourceProfile.READONLY_BYTES)
                self.assertEqual(caught.exception.code, self.cases['authority']['linked_incomplete_code'])


if __name__ == '__main__':
    unittest.main()
