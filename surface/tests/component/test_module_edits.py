"""Replay the independently frozen module editor/context contracts."""
from functools import partial
import json
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

from surface.tests.native import Diagnostic, request
from surface.tools.authored_source import Graph
from surface.tools import context, edit

HERE = Path(__file__).resolve().parents[1] / 'modules'
REPLACEMENT = json.loads((HERE / 'lookup.json').read_text())['replacement']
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
        self.api = request('api', path=self.path)

    def mutate(self, case):
        path = self.root/case['file']
        old, new = case['replace']
        self.assertIn(old, path.read_text())
        path.write_text(path.read_text().replace(old, new))

    def apply(self):
        return edit.apply(self.path, 'run', self.before['revision'],
                          REPLACEMENT)

    def test_unchanged_graph_accepts_only_root_body(self):
        result = self.apply()
        self.assertEqual(result['status'], 'applied')
        self.assertNotEqual(result['revision'], self.before['revision'])
        self.assertEqual(result['revision'], edit.inspect(self.path, 'run')['revision'])
        self.assertEqual(result['revision'], context.inspect(self.path, 'run')['revision'])
        self.assertEqual(result['revision_scope'], 'complete-module-source-graph')
        self.assertEqual(request('api', path=self.path), self.api)
        self.assertEqual({p.name: p.read_bytes() for p in self.root.glob('*.vive') if p != self.path},
                         self.dependencies)
        self.assertEqual(self.path.read_text(), self.original.decode().replace(
            self.before['body'], REPLACEMENT, 1))

    def test_private_dependency_change_refuses_even_with_unchanged_api(self):
        case = CASES['private-dependency-change-refuses-stale-edit']
        self.mutate(case)
        self.assertEqual(request('api', path=self.path), self.api)
        self.assertNotEqual(edit.inspect(self.path, 'run')['revision'], self.before['revision'])
        with self.assertRaises(edit.EditError) as caught:
            self.apply()
        self.assertEqual(caught.exception.code, case['expected'])
        self.assertEqual(self.path.read_bytes(), self.original)

    def test_swapping_import_targets_invalidates_the_edit(self):
        left, right = self.root / 'left.vive', self.root / 'right.vive'
        left.write_text('pub fn step():word => 7\n')
        right.write_text('pub fn step():word => 9\n')
        a, b = self.root / 'a.vive', self.root / 'b.vive'
        a.symlink_to(left)
        b.symlink_to(right)
        self.path.write_text('import "a.vive" as a\nimport "b.vive" as b\n'
                             'pub fn run():word\n  return a.step()?\n')
        revision = context.inspect(self.path, 'run')['revision']
        a.unlink()
        b.unlink()
        a.symlink_to(right)
        b.symlink_to(left)
        with self.assertRaises(edit.EditError) as caught:
            edit.apply(self.path, 'run', revision, '  return b.step()?\n')
        self.assertEqual(caught.exception.code, 'E_STALE')
        self.assertEqual(request('run', path=self.path, entry='run')['observation']['result'], 9)

    def test_a_temporary_import_cannot_validate_an_invalid_body(self):
        (self.root / 'left.vive').write_text('pub fn step(n:word):word => n\n')
        (self.root / 'right.vive').write_text('pub fn step():word => 7\n')
        alias = self.root / 'alias.vive'
        alias.symlink_to('left.vive')
        original = 'import "alias.vive"\npub fn run():word => 0\n'
        self.path.write_text(original)
        revision = edit.inspect(self.path, 'run')['revision']

        def redirected(op, **args):
            if op != 'authoring-context':
                return request(op, **args)
            alias.unlink()
            alias.symlink_to('right.vive')
            try:
                return request(op, **args)
            finally:
                alias.unlink()
                alias.symlink_to('left.vive')

        with patch.object(edit, 'Graph', partial(Graph, query=redirected)), self.assertRaises(Diagnostic) as error:
            edit.apply(self.path, 'run', revision, '=> alias.step()?\n')
        self.assertEqual(error.exception.code, 'S_STALE')
        self.assertEqual(self.path.read_text(), original)

    def test_local_changes_are_visible_beside_an_installed_namesake(self):
        local = self.root / 'std/words.vive'
        local.parent.mkdir()
        for path in ('std/words.vive', './std/words.vive', 'std/../std/words.vive'):
            self.path.write_text(f'import "{path}" as mine\nimport std.words\n'
                                 'pub fn run(data:span):word => mine.total()? + words.total(data)?\n')
            local.write_text('pub fn total():word => 7\n')
            selected = context.inspect(self.path, 'run', dependencies=True)
            calls = selected['functions']['run']['calls']
            self.assertEqual(len(calls), 2)
            files = context.inspect(self.path, 'run', output_format='source')['files']
            for target in calls:
                fn = selected['functions'][target]
                self.assertIn(fn['body'], files[fn['source']])
            revision = selected['revision']
            local.write_text('pub fn total():word => 9\n')
            with self.assertRaises(edit.EditError) as caught:
                edit.apply(self.path, 'run', revision, '=> 8')
            self.assertEqual(caught.exception.code, 'E_STALE')

    def test_domain_dependency_change_refuses_stale_edit(self):
        case = CASES['domain-dependency-change-refuses-stale-edit']
        # A signature shows the nominal name. Probe the changed input bound directly.
        call = dict(path=self.path, entry="run", inputs=[8])
        with self.assertRaises(Diagnostic) as invalid:
            request("run", **call)
        self.assertEqual(invalid.exception.code, "S_INPUT")
        self.mutate(dict(case, replace=("N = 0..=7", "N = 0..=8")))
        self.assertEqual(request("run", **call)["observation"]["status"], "err")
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

    def test_edit_checks_the_bundled_byte_library_and_its_provider(self):
        self.path.write_text('import std.byte_copy (byte_copy)\n'
                             'pub fn copy(src:bytes, dst:mutbytes):word => byte_copy(src, dst)?\n')
        inspected = edit.inspect(self.path, 'copy')
        body = '=> byte_copy(src[..], dst)?'
        edit.apply(self.path, 'copy', inspected['revision'], body)
        self.assertEqual(edit.inspect(self.path, 'copy')['body'], body)

    def test_edit_splices_a_conditional_expression_body(self):
        self.path.write_text('pub fn pick(x:word):word => if x > 0 then x else 1 /* tail */\n')
        draft = edit.inspect(self.path, 'pick')
        body = draft['body'].replace('if x > 0 then x else 1', 'x + 2')
        edit.apply(self.path, 'pick', draft['revision'], body)
        self.assertEqual(edit.inspect(self.path, 'pick')['body'], '=> x + 2 /* tail */')
        self.assertEqual(request('run', path=self.path, entry='pick', inputs=[0])['observation']['result'], 2)

    def test_context_expansion_reads_the_actual_dependency_body(self):
        case = CASES['context-expansion-uses-actual-dependency-file']
        result = context.inspect(self.path, case['entry'], dependencies=True)
        functions = result['functions']
        self.assertEqual(set(functions), {'run', 'units.vive::bump', 'units.vive::step'})
        self.assertEqual(functions['units.vive::step']['body'], '=> n + 1')
        self.assertEqual(functions['units.vive::step']['source'], 'units.vive')
        self.assertFalse(functions['units.vive::step']['public'])
        self.assertTrue(functions['units.vive::bump']['public'])
        self.assertEqual(result['revision_scope'], case['revision_scope'])
        self.assertEqual(result['revision'], self.before['revision'])
        self.assertEqual(self.path.read_bytes(), self.original)

    def test_root_editor_refuses_imported_body_selection(self):
        case = CASES['root-editor-cannot-select-imported-body']
        for operation in (
            lambda: edit.inspect(self.path, 'u.bump'),
            lambda: edit.apply(self.path, 'u.bump', self.before['revision'], '=> Err(0)'),
        ):
            with self.assertRaises(edit.EditError) as caught:
                operation()
            self.assertEqual(caught.exception.code, case['expected'])
        self.assertEqual(self.path.read_bytes(), self.original)


if __name__ == '__main__':
    unittest.main()
