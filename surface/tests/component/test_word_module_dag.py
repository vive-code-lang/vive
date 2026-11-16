"""Original and reconstructed readonly word-window graph authority."""
from contextlib import contextmanager
from pathlib import Path
import shutil
import tempfile
import unittest


from surface.tests.native import Diagnostic, export, load, request
HERE = Path(__file__).resolve().parents[1] / 'libraries/word-spans/module-dag'


class WordModuleDAG(unittest.TestCase):
    @contextmanager
    def project(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for path in HERE.glob('*.vive'):
                shutil.copy2(path, root / path.name)
            yield root, root / 'source.vive'

    def test_shared_diamond_and_domain_leaf_emit_both_normal_routes(self):
        with self.project() as (_, source):
            checked = load(source)
            self.assertEqual(set(checked.api()['functions']), {'pick', 'total', 'small', 'reuse'})
            self.assertNotIn('types.Unused', checked.api('pick')['domains'])
            for entry in ['pick', 'total', 'small', 'reuse']:
                for calls in ('inline', 'shared'):
                    text, mapping = export(checked, entry, calls=calls)
                    self.assertTrue(text)
                    self.assertTrue(mapping)

    def test_unused_prototype_forwarding_and_mixed_carriers_stay_excluded(self):
        additions = [
            ('types.vive', 'unused()->Word;'),
            ('types.vive', 'unused(view input:Bytes)->Word {return Word(0);}'),
            ('types.vive', 'unused(view input:host Order)->Word {return Word(0);}'),
            ('types.vive', 'record Hidden {value:Word;}'),
            ('left.vive', 'pub alias=cell.pick();'),
        ]
        for file, addition in additions:
            with self.subTest(addition=addition), self.project() as (root, source):
                path = root / file
                path.write_text(path.read_text()+'\n'+addition+'\n')
                with self.assertRaises(Diagnostic) as caught:
                    load(source)
                self.assertEqual(caught.exception.code, 'S_VIEW')

    def test_edit_access_raw_profile_and_private_domains_do_not_gain_admission(self):
        with self.project() as (_, source), self.assertRaises(Diagnostic):
            load(source, source_profile='control')
        with self.project() as (root, source):
            path = root / 'cell.vive'
            path.write_text(path.read_text().replace('view input', 'edit input'))
            with self.assertRaises(Diagnostic) as caught:
                load(source)
            self.assertEqual(caught.exception.code, 'S_VIEW')
        with self.project() as (root, source):
            path = root / 'types.vive'
            path.write_text(path.read_text().replace('pub domain Index', 'domain Index'))
            with self.assertRaises(Diagnostic) as caught:
                load(source)
            self.assertEqual(caught.exception.code, 'S_VISIBILITY')

    def test_scalar_only_public_root_cannot_borrow_private_word_authority(self):
        with self.project() as (_, source):
            source.write_text(source.read_text().replace('pub ', '')+
                '\npub run()->t.Index {return t.Index(0);}')
            with self.assertRaises(Diagnostic) as caught:
                load(source)
            self.assertEqual(caught.exception.code, 'S_VIEW')

    def test_editing_the_diamond_rechecks_current_imports_and_members(self):
        edges = [
            ('left.vive', 'import cell;', 'import absent;', 'S_IMPORT'),
            ('source.vive', 'import right;', 'import right as left;', 'S_IMPORT'),
            ('source.vive', 'import left;', 'import left as again;', 'S_IMPORT'),
            ('left.vive', 'pub pick(', 'pick(', 'S_VISIBILITY'),
            ('source.vive', 'left.pick(', 'left.ghost(', 'S_VISIBILITY'),
            ('types.vive', 'module types;', 'module types; import left;', 'S_IMPORT'),
            ('cell.vive', 'module cell;', 'module cell; import left;', 'S_IMPORT'),
        ]
        with self.project() as (_, source):
            graph = request('authoring-graph', path=source)
            files = {row['logical']: row['source'] for row in graph['files']}
            self.assertEqual(set(files), {'source.vive', 'cell.vive', 'left.vive', 'right.vive', 'types.vive'})
            program = load(source)
            self.assertEqual(request('api', **program.fields, files=files, entry='pick'), program.api('pick'))
            for name, before, after, code in edges:
                with self.subTest(file=name, change=after):
                    self.assertIn(before, files[name])
                    changed = {**files, name: files[name].replace(before, after, 1)}
                    with self.assertRaises(Diagnostic) as caught:
                        request('api', **program.fields, files=changed, entry='pick')
                    self.assertEqual(caught.exception.code, code)

    def test_shared_target_alias_preserves_canonical_API(self):
        with self.project() as (_, source):
            before = load(source).api('pick')
            source.write_text(source.read_text().replace('import left;', 'import left; import left as again;')
                .replace('return left.pick(', 'return again.pick('))
            self.assertEqual(load(source).api('pick'), before)

    def test_existing_module_and_reconstructed_depth_limits_remain(self):
        for count in [17, 31, 32]:
            with tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                for i in range(count):
                    (root / f'leaf{i}.vive').write_text(f'module leaf{i}; pub domain N=0..1;')
                source = root / 'source.vive'
                source.write_text('module root; '+''.join(f'import leaf{i}; ' for i in range(count))+
                    'pub domain I=0..18446744073709551615; '
                    'helper(view input:Words)->I {return I(input.len);} '
                    'pub run(view input:Words)->I {return helper(input[0..I(input.len)]);}')
                if count == 32:
                    with self.assertRaises(Diagnostic) as caught:
                        load(source)
                    self.assertEqual(caught.exception.code, 'S_LIMIT')
                elif count == 31:
                    load(source)
                else:
                    program = load(source)
                    source.write_text(source.read_text().replace(
                        ''.join(f'import leaf{i}; ' for i in range(count)), 'import leaf0; '))
                    for i in range(count - 1):
                        leaf = root / f'leaf{i}.vive'
                        leaf.write_text(leaf.read_text().replace(';', f'; import leaf{i+1};', 1))
                    with self.assertRaises(Diagnostic) as caught:
                        program.api('run')
                    self.assertEqual(caught.exception.code, 'S_LIMIT')


if __name__ == '__main__':
    unittest.main()
