"""Frozen mutable forwarding Source contracts; runtime/tool histories separate."""
from contextlib import contextmanager
import json
from pathlib import Path
import tempfile
import unittest
from surface.tests.native import Diagnostic, Provider, export, load
from surface.tools.authored_source import Graph
from surface.tests.component.test_byte_reborrows import interface, readonly_boundary
from surface.tools import context, edit
from surface.tools.core_interface import ProviderSource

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

    @contextmanager
    def checked(self, files=None, *, profile='readonly-bytes', provider=True):
        files = sources(self.cases) if files is None else files
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name, source in files.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(source)
            library = Provider.for_source(HERE / 'provider.vive', interface(), root) if provider else None
            yield load(root / 'source.vive', library, source_profile=profile)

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
                        core, mapping = export(value, entry, calls=style)
                        self.assertTrue(mapping); self.assertIn(':mutbytes', core)
                        readonly_boundary(self, core, 'first' if entry == 'nullary' else 'observe')
                        self.assertEqual({row['source'] for row in mapping}, {'source.vive', 'byte_reborrow.vive'})
                        self.assertTrue(all(1 <= row['core_line'] <= len(core.splitlines()) for row in mapping))

    def test_twelve_target_binding_mode_and_complete_graph_refusals(self):
        self.assertEqual(len(self.cases['refused']), 12)
        for row in self.cases['refused']:
            with self.subTest(case=row['id']):
                if row['id'] == 'N12-extra-client-import':
                    with self.checked(sources(self.cases, refusal=row)): pass
                    continue
                with self.assertRaises(Diagnostic) as caught:
                    with self.checked(sources(self.cases, refusal=row)):
                        pass
                expected = 'S_LIBRARY' if row['id'] == 'N10-unused-closed-resource' else row['proposed_code']
                self.assertEqual(caught.exception.code, expected)

    def test_raw_profile_and_missing_provider_remain_refused(self):
        for row in self.cases['profiles']:
            options = dict(profile='control') if row.get('profile') == 'CONTROL' else dict(provider=False)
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
        with self.checked() as value:
            root = Path(value.fields['path']).parent
            initial = {name: (root / name).read_bytes() for name in sources(self.cases)}
            revision = context.inspect(root / 'source.vive', 'seeded',
                                       library=ProviderSource(HERE / 'provider.vive', interface()))['revision']
            for operation in [lambda: edit.inspect(root / 'source.vive', 'seeded'),
                              lambda: edit.apply(root / 'source.vive', 'seeded', revision, '{return Err(0);}')]:
                with self.assertRaises(edit.EditError) as caught:
                    operation()
                self.assertEqual(caught.exception.code, 'E_ENTRY')
            self.assertEqual({name: (root / name).read_bytes() for name in initial}, initial)

    def test_linked_view_rechecks_authored_target_after_private_or_alias_change(self):
        with self.checked() as value:
            entry = Path(value.fields['path'])
            library = entry.parent / 'byte_reborrow.vive'
            original = library.read_text()
            graph = Graph(entry, entry.read_bytes())
            self.assertEqual(value.api('seeded'), self.cases['api_literals']['seeded'])
            self.assertTrue(graph.unchanged())

            library.write_text(original.replace('pub whole(', 'whole(', 1))
            self.assertFalse(graph.unchanged())
            with self.assertRaises(Diagnostic) as error:
                load(entry, Provider.for_source(HERE / 'provider.vive', interface()))
            self.assertEqual(error.exception.code, 'S_VISIBILITY')

            library.write_text(original)
            entry.write_text(entry.read_text().replace(' as policy;', ' as hidden;', 1))
            with self.assertRaises(Diagnostic) as error:
                load(entry, Provider.for_source(HERE / 'provider.vive', interface()))
            self.assertEqual(error.exception.code, 'S_IMPORT')

if __name__ == '__main__':
    unittest.main()
