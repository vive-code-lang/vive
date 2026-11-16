"""Independent visibility corpus and filesystem/dependency holdouts."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tools.authored_source import Graph


HERE = Path(__file__).resolve().parents[1] / 'modules'


class Modules(unittest.TestCase):
    def test_requested_entry_retarget_invalidates_an_equal_byte_graph(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            for name in ('first', 'second'):
                target = root / name
                target.mkdir()
                (target / 'entry.vive').write_text('module entry; pub run(x:Bool)->Bool { return x; }\n')
            alias = root / 'active'
            alias.symlink_to('first', target_is_directory=True)
            requested = alias / 'entry.vive'
            graph = Graph(requested, requested.read_bytes())
            self.assertTrue(graph.unchanged())

            replacement = root / 'next'
            replacement.symlink_to('second', target_is_directory=True)
            replacement.replace(alias)
            self.assertFalse(graph.unchanged())

    def fixture(self, root):
        root.mkdir(exist_ok=True)
        for path in (HERE/'fixtures').glob('*.vive'):
            shutil.copy(path,root/path.name)
        return root/'entry.vive'

    def test_frozen_visibility_nominality_and_loading_refusals(self):
        cases=json.loads((HERE/'rejections.json').read_text())['cases']
        for case in cases:
            with self.subTest(case=case['id']), tempfile.TemporaryDirectory() as directory:
                root=Path(directory);entry=self.fixture(root)
                entry.write_text(case['source'])
                for path,text in case['files'].items():(root/path).write_text(text)
                with self.assertRaises(Diagnostic) as caught:load(entry)
                self.assertEqual(caught.exception.code,case['diagnostic'])
                self.assertIn(caught.exception.token.source,
                              {'entry.vive','units.vive','b.vive'})

    def test_alias_diamond_private_names_and_closed_api(self):
        checked=load(HERE/'fixtures/entry.vive')
        path = HERE/'fixtures/entry.vive'
        self.assertEqual(len(Graph(path, path.read_bytes()).source_files()), 5)
        api=checked.api('alias')
        self.assertEqual(api['domains'],{'units.N':[0,7],'units.E':[0,1]})
        self.assertEqual(api['functions']['alias']['result'],{'Result':['units.N','units.E']})
        self.assertEqual(set(checked.functions['diamond']['calls']),{'left.forward','right.forward'})
        self.assertEqual(set(checked.functions['left.adjust']['calls']),{'left.step'})
        self.assertEqual(set(checked.functions['right.adjust']['calls']),{'right.step'})
        self.assertNotIn('units.Small',checked.api()['domains'])
        self.assertNotIn('left.step',checked.api()['functions'])
        for name in ('left.forward','right.forward'):
            self.assertEqual(checked.functions[name]['result'], {'Result':['units.N','units.E']})
        with tempfile.TemporaryDirectory() as directory:
            entry=self.fixture(Path(directory))
            entry.write_text(entry.read_text().replace('as u;', 'as q;').replace('u.', 'q.'))
            self.assertEqual(load(entry).api(),checked.api())

    def test_dependency_edit_changes_snapshot_not_unchanged_public_contract(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);entry=self.fixture(root)
            old=load(entry)
            graph=Graph(entry, entry.read_bytes())
            self.assertTrue(graph.unchanged())
            dependency=root/'units.vive'
            dependency.write_text(dependency.read_text().replace('n + 1','n + 2'))
            self.assertFalse(graph.unchanged())
            new=load(entry)
            self.assertEqual(old.api(),new.api())
            new_files = Graph(entry, entry.read_bytes()).source_files()
            self.assertNotEqual(graph.source_files(),new_files)
            self.assertIn('n + 1',graph.source_files()['units.vive'])
            self.assertIn('n + 2',new_files['units.vive'])

    def test_dependency_locations_survive_both_emission_strategies(self):
        for strategy in ('inline','shared'):
            checked=load(HERE/'fixtures/entry.vive')
            text,mapping=export(checked, 'narrowed', calls=strategy)
            self.assertTrue(text)
            self.assertEqual({r['source'] for r in mapping},{'entry.vive','units.vive'})
            self.assertTrue(any(r['source']=='units.vive' and r['line']==11 for r in mapping))

    def test_nested_paths_and_symlink_escape(self):
        with tempfile.TemporaryDirectory() as directory:
            parent=Path(directory);root=parent/'project';root.mkdir()
            (root/'pkg').mkdir()
            (root/'pkg/types.vive').write_text('module pkg.types; pub domain N=0..7;')
            entry=root/'entry.vive'
            entry.write_text('module entry; import pkg.types as t; pub run(n:t.N)->t.N{return n;}')
            self.assertEqual(load(entry).api('run')['domains'],{'pkg.types.N':[0,7]})
            outside=parent/'outside.vive'
            outside.write_text('module escape; pub domain N=0..7;')
            (root/'escape.vive').symlink_to(outside)
            entry.write_text('module entry; import escape; pub run(n:escape.N)->escape.N{return n;}')
            with self.assertRaises(Diagnostic) as caught:load(entry)
            self.assertEqual(caught.exception.code,'S_IMPORT')
            self.assertIn('escapes',caught.exception.message)

    def test_module_graph_budgets_are_aggregate(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);entry=root/'entry.vive'
            base='pub domain N=0..7; pub run(n:N)->N{return n;}'
            for i in range(32):(root/f'm{i}.vive').write_text(f'module m{i}; pub domain N=0..7;')
            imports=''.join(f'import m{i};' for i in range(31))
            entry.write_text('module entry;'+imports+base)
            self.assertEqual(len(Graph(entry, entry.read_bytes()).source_files()),32)
            entry.write_text('module entry;'+imports+'import m31;'+base)
            with self.assertRaises(Diagnostic) as caught:load(entry)
            self.assertEqual(caught.exception.code,'S_LIMIT')
            for i in range(17):
                tail=f'import m{i+1};' if i<16 else ''
                (root/f'm{i}.vive').write_text(f'module m{i};'+tail+'pub domain N=0..7;')
            entry.write_text('module entry; import m0;'+base)
            with self.assertRaises(Diagnostic) as caught:load(entry)
            self.assertEqual(caught.exception.code,'S_LIMIT')
            for i in range(6):
                (root/f'm{i}.vive').write_text(f'module m{i};/*'+('x'*50000)+'*/pub domain N=0..7;')
            entry.write_text('module entry;'+''.join(f'import m{i};' for i in range(6))+base)
            with self.assertRaises(Diagnostic) as caught:load(entry)
            self.assertEqual(caught.exception.code,'S_LIMIT')

    def test_cached_dependency_cannot_hide_graph_depth(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);entry=root/'entry.vive'
            for i in range(17):
                tail=f'import m{i+1};' if i<16 else ''
                (root/f'm{i}.vive').write_text(f'module m{i};'+tail+'pub domain N=0..7;')
            for imports in ('import m16; import m0;', 'import m0; import m16;'):
                entry.write_text('module entry;'+imports+'pub domain N=0..7;pub run(n:N)->N{return n;}')
                with self.subTest(imports=imports), self.assertRaises(Diagnostic) as caught:
                    load(entry)
                self.assertEqual(caught.exception.code,'S_LIMIT')
            entry.write_text('module entry;import m16;import m1;pub domain N=0..7;pub run(n:N)->N{return n;}')
            self.assertEqual(len(Graph(entry, entry.read_bytes()).source_files()),17)


if __name__=='__main__':unittest.main()
