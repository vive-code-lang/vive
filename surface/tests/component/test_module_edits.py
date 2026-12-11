"""Replay the independently frozen module editor/context contracts."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

from surface.tests.native import load
from surface.tools.authored_source import Graph
from surface.tools import context, edit, typed_draft

HERE = Path(__file__).resolve().parents[1] / 'modules'
CASES = {case['id']: case for case in json.loads((HERE/'edit-cases.json').read_text())['cases']}


class ModuleEdits(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        for path in (HERE/'fixtures').glob('*.vive'):
            shutil.copy(path, self.root/path.name)
        self.path = self.root/'entry.vive'
        self.original = self.path.read_bytes()
        self.dependencies = {p.name: p.read_bytes() for p in self.root.glob('*.vive') if p != self.path}
        self.before = edit.inspect(self.path, 'run')
        self.api = load(self.path).api()

    def mutate(self, case):
        path = self.root/case['file']
        old, new = case['replace']
        self.assertIn(old, path.read_text())
        path.write_text(path.read_text().replace(old, new))

    def apply(self):
        return edit.apply(self.path, 'run', self.before['revision'],
                          CASES['unchanged-graph-accepts']['replacement'])

    def test_unchanged_graph_accepts_only_root_body(self):
        result = self.apply()
        self.assertEqual(result['status'], 'applied')
        self.assertNotEqual(result['revision'], self.before['revision'])
        self.assertEqual(result['revision'], edit.inspect(self.path, 'run')['revision'])
        self.assertEqual(result['revision'], context.inspect(self.path, 'run')['revision'])
        self.assertEqual(result['revision_scope'], 'complete-module-source-graph')
        self.assertEqual(load(self.path).api(), self.api)
        self.assertEqual({p.name: p.read_bytes() for p in self.root.glob('*.vive') if p != self.path},
                         self.dependencies)
        self.assertEqual(self.path.read_text(), self.original.decode().replace(
            self.before['body'], CASES['unchanged-graph-accepts']['replacement'], 1))

    def test_private_dependency_change_refuses_even_with_unchanged_api(self):
        case = CASES['private-dependency-change-refuses-stale-edit']
        self.mutate(case)
        self.assertEqual(load(self.path).api(), self.api)
        self.assertNotEqual(edit.inspect(self.path, 'run')['revision'], self.before['revision'])
        with self.assertRaises(edit.EditError) as caught:
            self.apply()
        self.assertEqual(caught.exception.code, case['expected'])
        self.assertEqual(self.path.read_bytes(), self.original)

    def test_domain_dependency_change_refuses_stale_edit(self):
        case = CASES['domain-dependency-change-refuses-stale-edit']
        self.mutate(case)
        self.assertNotEqual(load(self.path).api(), self.api)
        with self.assertRaises(edit.EditError) as caught:
            self.apply()
        self.assertEqual(caught.exception.code, case['expected'])
        self.assertEqual(self.path.read_bytes(), self.original)

    def test_dependency_change_during_validation_refuses_publication(self):
        case = CASES['dependency-change-during-validation']
        check = Graph.selection
        def outside_edit(graph, entry, library=None, **options):
            checked = check(graph, entry, library, **options)
            self.mutate(case)
            return checked
        with patch.object(Graph, 'selection', outside_edit), self.assertRaises(edit.EditError) as caught:
            self.apply()
        self.assertEqual(caught.exception.code, case['expected'])
        self.assertEqual(self.path.read_bytes(), self.original)
        self.assertEqual(list(self.root.glob('.*.edit-*')), [])

    def test_draft_uses_bundled_byte_library_and_its_provider(self):
        shutil.copyfile(HERE.parent/'stdlib/bytes/client.vive', self.path)
        inspected = edit.inspect(self.path, 'window_reverse')
        draft = typed_draft.preview(self.path, 'window_reverse', 9, 3, expected=inspected['revision'])
        self.assertEqual(draft['focus']['original'], 'b.reverse(input[first..last])')

    def test_draft_splices_a_conditional_expression_body(self):
        self.path.write_text('module main;\npub pick(x:Word) -> Word => if x > 0 then x else 1 /* tail */;')
        location = (self.path, 'pick', 2, 26)
        draft = typed_draft.preview(*location)
        self.assertEqual(draft['focus']['original'], 'if x > 0 then x else 1')
        candidate = typed_draft.splice(*location, 'x + 2', expected=draft['revision'])
        self.assertEqual(candidate['body'], '=> x + 2 /* tail */;')
        edit.apply(self.path, 'pick', draft['revision'], candidate['body'])
        self.assertEqual(typed_draft.preview(*location)['focus']['original'], 'x + 2')

    def test_context_expansion_reads_the_actual_dependency_body(self):
        case = CASES['context-expansion-uses-actual-dependency-file']
        result = context.inspect(self.path, case['entry'], dependencies=True)
        self.assertEqual(sorted(result['functions']), case['reachable'])
        self.assertEqual(result['functions']['units.step']['body'], case['private_helper_body'])
        self.assertEqual(result['functions']['units.step']['source'], 'units.vive')
        self.assertFalse(result['functions']['units.step']['module_public'])
        self.assertTrue(result['functions']['units.bump']['module_public'])
        self.assertFalse(result['functions']['units.bump']['public'])
        self.assertEqual(result['revision_scope'], case['revision_scope'])
        self.assertEqual(result['revision'], self.before['revision'])
        self.assertEqual(self.path.read_bytes(), self.original)

    def test_root_editor_refuses_imported_body_selection(self):
        case = CASES['root-editor-cannot-select-imported-body']
        for operation in (
            lambda: edit.inspect(self.path, case['entry']),
            lambda: edit.apply(self.path, case['entry'], self.before['revision'], '{ return n; }'),
        ):
            with self.assertRaises(edit.EditError) as caught:
                operation()
            self.assertEqual(caught.exception.code, case['expected'])
        self.assertEqual(self.path.read_bytes(), self.original)


if __name__ == '__main__':
    unittest.main()
