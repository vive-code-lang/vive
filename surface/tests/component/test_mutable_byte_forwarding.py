"""Frozen mutable forwarding Source contracts; runtime/tool histories separate."""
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
from surface.tools import context, edit

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/libraries/mutable-byte-forwarding'


def sources(packet, refusal=None, explicit=False):
    key = 'explicit_control' if explicit else None
    definition = packet[key] if key else packet['accepted'][0]
    files = {name: (HERE / path).read_text() for name, path in definition['files'].items()}
    if refusal:
        name = refusal['file']; text = files[name]
        for before, after in refusal.get('replace_once', []):
            if text.count(before) != 1:
                raise ValueError('nonunique literal edit: ' + before)
            text = text.replace(before, after, 1)
        files[name] = text + refusal.get('append', '')
        files.update(refusal.get('extra_files', {}))
    return files


class MutableByteForwarding(unittest.TestCase):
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
    def checked(self, files=None, *, profile=SourceProfile.READONLY_BYTES, provider=True, capture=False):
        files = sources(self.cases) if files is None else files
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name, text in files.items():
                path = root / name; path.parent.mkdir(parents=True, exist_ok=True); path.write_text(text)
            library = CoreLibrary.for_source(HERE / 'provider.vive', deepcopy(interface()), root) if provider else None
            if capture:
                seen = {'provider': library}
                original_preflight = counts.preflight
                def original_probe(groups, profile):
                    groups = tuple(groups)
                    if 'original_groups' not in seen:
                        seen['original_groups'] = deepcopy(groups)
                    return original_preflight(groups, profile)
                def receiver(*args, **kwargs):
                    seen['parsed'] = deepcopy(kwargs['parsed'])
                    seen['library'] = args[1] if len(args) > 1 else kwargs.get('library')
                    return Checked(*args, **kwargs)
                with patch('surface.compiler.modules.Checked', side_effect=receiver), patch(
                        'surface.compiler.count_iteration.preflight', side_effect=original_probe):
                    value = load(root / 'source.vive', library, source_profile=profile)
                yield value, root, seen
            else:
                yield load(root / 'source.vive', library, source_profile=profile)

    def emit(self, value, entry, style):
        return Emitter(value).program_export(entry) if style == 'inline' else emit_shared(value, entry)

    def test_exact_library_provider_and_seeded_effect_are_explicit_reuses(self):
        old = ROOT / 'surface/tests/libraries/mutable-byte-modules'
        for name in ['byte_reborrow.vive', 'provider.vive']:
            self.assertEqual((HERE / name).read_bytes(), (old / name).read_bytes())
        original = json.loads((old / 'CASES.json').read_text())
        self.assertEqual(self.cases['exact_reuse']['runtime'], original['exact_reuse']['runtime'])
        row, = self.cases['seeded_reuse']
        reused = original['exact_reuse']['runtime']['original_rows'][0]
        self.assertEqual(reused['inputs'], [5, 7]); self.assertEqual(row['inputs'], [7])
        self.assertEqual(row['expected_words'], reused['expected_words'])
        self.assertEqual(row['final_bytes'], reused['final_bytes'])
        self.assertEqual(row['expected_words'], [0, 507])
        self.assertFalse(any('for ' in value for value in sources(self.cases).values()))

    def test_static_and_explicit_seven_APIs_keep_unbound_root_and_scalar_identity(self):
        for explicit in [False, True]:
            with self.subTest(explicit=explicit), self.checked(sources(self.cases, explicit=explicit)) as value:
                for entry, expected in self.cases['api_literals'].items():
                    self.assertEqual(value.api(entry), expected)
                self.assertEqual(value.api('seeded')['functions']['seeded']['parameters'],
                                 [['input', 'Bytes'], ['b', 'byte_reborrow.Value']])
                self.assertEqual(value.api('seeded')['functions']['seeded']['access'], {'input': 'edit'})

    def test_both_routes_keep_actual_bytes_adapters_and_executable_source_roles(self):
        with self.checked() as value:
            for entry in self.cases['api_literals']:
                for style in ['inline', 'shared']:
                    with self.subTest(entry=entry, style=style):
                        core, mapping = self.emit(value, entry, style)
                        self.assertTrue(mapping); self.assertIn(':mutbytes', core)
                        readonly_boundary(self, core, 'first' if entry == 'nullary' else 'observe')
                        self.assertEqual({row['source'] for row in mapping}, {'source.vive', 'byte_reborrow.vive'})
                        self.assertTrue(all(1 <= row['core_line'] <= len(core.splitlines()) for row in mapping))

    def test_twelve_target_binding_mode_and_complete_graph_refusals(self):
        self.assertEqual(len(self.cases['refused']), 12)
        for row in self.cases['refused']:
            with self.subTest(case=row['id']):
                with self.assertRaises(Diagnostic) as caught:
                    with self.checked(sources(self.cases, refusal=row)):
                        pass
                self.assertEqual(caught.exception.code, row['proposed_code'])

    def test_raw_profile_and_missing_provider_remain_refused(self):
        for row in self.cases['profiles']:
            options = dict(profile=SourceProfile.CONTROL) if row.get('profile') == 'CONTROL' else dict(provider=False)
            with self.subTest(case=row['id']):
                with self.assertRaises(Diagnostic) as caught:
                    with self.checked(**options):
                        pass
                reviewed = 'S_UNSUPPORTED' if row['id'] == 'R02-missing-provider' else row['proposed_code']
                self.assertEqual(caught.exception.code, reviewed)

    def test_context_preserves_authored_static_form_bound_scalar_and_qualified_modes(self):
        with self.checked() as value:
            view = context.describe(value, 'seeded', dependencies=True)
            functions = view['functions']
            self.assertEqual(functions['seeded']['declaration'], 'pub seeded = policy.whole(a:5);')
            self.assertEqual(functions['seeded']['bound_literals'], [['a', 5]])
            self.assertEqual(functions['seeded']['parameters'],
                             [['input', 'Bytes', 'edit'], ['b', 'byte_reborrow.Value']])
            self.assertEqual(functions['byte_reborrow.whole']['parameters'][0], ['input', 'Bytes', 'edit'])
            self.assertEqual(functions['byte_reborrow.read_value']['parameters'], [['input', 'Bytes', 'view']])
            self.assertEqual({row['source'] for row in functions.values()}, {'source.vive', 'byte_reborrow.vive'})
            self.assertIsInstance(json.dumps(view), str)

    def test_static_declaration_has_no_body_editor_permission_or_mutation(self):
        with self.checked(capture=True) as (value, root, seen):
            initial = {name: (root / name).read_bytes() for name in sources(self.cases)}
            revision = context.inspect(root / 'source.vive', 'seeded', library=seen['provider'])['revision']
            for operation in [lambda: edit.inspect(root / 'source.vive', 'seeded'),
                              lambda: edit.apply(root / 'source.vive', 'seeded', revision, '{return Err(0);}')]:
                with self.assertRaises(edit.EditError) as caught:
                    operation()
                self.assertEqual(caught.exception.code, 'E_ENTRY')
            self.assertEqual({name: (root / name).read_bytes() for name in initial}, initial)

    def test_no_count_original_target_facts_and_Linked_partitions_are_rechecked(self):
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
                with self.subTest(field=field):
                    with self.assertRaises(Diagnostic) as caught:
                        byte_calls.preflight(modules, SourceProfile.READONLY_BYTES,
                            groups=(replace(groups[0], **{field: None}), *groups[1:]))
                    self.assertEqual(caught.exception.code, self.cases['authority']['original_missing_field_code'])
        with self.checked(capture=True) as (value, root, seen):
            replay = Checked(sources(self.cases)['source.vive'], seen['library'], parsed=deepcopy(seen['parsed']),
                             source_profile=SourceProfile.READONLY_BYTES)
            self.assertEqual(replay.api('seeded'), self.cases['api_literals']['seeded'])
            for defect in self.cases['authority']['variants']:
                parsed = deepcopy(seen['parsed']); parts = parsed.count_authority
                if defect == 'empty': parsed.count_authority = ()
                elif defect == 'missing-module': parsed.count_authority = parts[:1]
                elif defect == 'omitted-function':
                    parsed.count_authority = tuple(replace(part, functions=part.functions - {'seeded'}) for part in parts)
                elif defect == 'overlap': parsed.count_authority = (*parts, parts[-1])
                else:
                    first, *rest = parts
                    parsed.count_authority = (replace(first, aliases=(('policy', 'absent'),)), *rest)
                with self.subTest(defect=defect), self.assertRaises(Diagnostic) as caught:
                    Checked(sources(self.cases)['source.vive'], seen['library'], parsed=parsed,
                            source_profile=SourceProfile.READONLY_BYTES)
                self.assertEqual(caught.exception.code, self.cases['authority']['linked_incomplete_code'])


if __name__ == '__main__':
    unittest.main()
