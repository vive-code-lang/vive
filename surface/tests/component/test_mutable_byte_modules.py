"""Independent two-module byte contracts; no Core queries or program execution."""
from contextlib import contextmanager
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, export, load, request
from surface.tools.authored_source import Graph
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
            entry = Path(value.fields['path'])
            self.assertEqual(set(Graph(entry, entry.read_bytes()).source_files()), {'source.vive', 'byte_reborrow.vive'})
            self.assertNotIn('byte_reborrow.read_value', value.api()['functions'])
            self.assertNotIn('byte_reborrow.observe', value.api()['functions'])

    def test_both_routes_preserve_actual_readonly_boundaries_and_source_roles(self):
        with self.checked() as value:
            for entry in self.cases['accepted'][0]['entries']:
                for style in ['inline', 'shared']:
                    with self.subTest(entry=entry, style=style):
                        core, mapping = export(value, entry, calls=style)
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
                    core, mapping = export(value, entry, calls=style)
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
                if row['id'] in ('N06-unused-Words', 'N09-transitive-import', 'N11-no-byte-client'):
                    with self.checked(sources(self.cases, refusal=row)): pass
                elif row['id'] == 'N10-unused-static-forwarding':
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
                    errors = {'N05-unused-closed-resource': 'S_LIBRARY', 'N07-unused-host': 'S_TYPE',
                              'N08-unused-projection': 'S_LIBRARY', 'N12-client-Bytes-is-a-scalar': 'S_RESOURCE'}
                    self.assertEqual(caught.exception.code, errors.get(row['id'], row['proposed_code']))

    def test_raw_profile_and_missing_provider_do_not_grant_authority(self):
        for row in self.cases['profile_refusals']:
            options = dict(profile='control') if row.get('profile') == 'CONTROL' else dict(provider=False)
            with self.subTest(case=row['id']):
                with self.assertRaises(Diagnostic) as caught:
                    with self.checked(**options):
                        pass
                self.assertEqual(caught.exception.code, row['proposed_code'])

    def test_captured_byte_modules_replay_original_files_and_refuse_incomplete_graphs(self):
        with self.checked() as value:
            root = Path(value.fields['path']).parent
            snapshot = request('authoring-graph', path=value.fields['path'])
            topology = snapshot['capture']
            documents = {row['path']: row['source'] for row in snapshot['files']}
            dependency = root / 'byte_reborrow.vive'
            entry = root / 'source.vive'
            # Import resolution must use both saved documents after both originals move.
            dependency.rename(dependency.with_suffix('.saved'))
            entry.rename(entry.with_suffix('.saved'))

            def replay(graph, files):
                return request('authoring-context', **value.fields, capture=graph, files=files,
                               entry='whole', context=True, dependencies=True)['description']

            view = replay(topology, documents)
            self.assertEqual(view['functions']['byte_reborrow.whole']['parameters'][0], ['input', 'Bytes', 'edit'])
            self.assertEqual(view['functions']['byte_reborrow.read_value']['parameters'][0], ['input', 'Bytes', 'view'])

            without_dependency = {k: v for k, v in documents.items() if k != str(dependency)}
            root_only = {**topology, 'logicalFiles': [row for row in topology['logicalFiles'] if row[0] == 'source.vive']}
            for graph, files, code in [
                (topology, without_dependency, 'S_IMPORT'),
                (root_only, documents, 'S_IMPORT'),
                (topology, {**documents, str(dependency): documents[str(dependency)].replace('pub whole(', 'whole(', 1)}, 'S_VISIBILITY'),
                (topology, {**documents, str(entry): documents[str(entry)].replace(' as policy;', ' as hidden;', 1)}, 'S_IMPORT'),
            ]:
                with self.subTest(code=code), self.assertRaises(Diagnostic) as caught:
                    replay(graph, files)
                self.assertEqual(caught.exception.code, code)


if __name__ == '__main__':
    unittest.main()
