"""Count/Words admission and reconstructed authority, separate from runtime."""
from contextlib import contextmanager
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.native import Diagnostic, check, export, load


HERE = Path(__file__).resolve().parents[1] / 'count-iteration/words'
STANDALONE = '''module words;
pub domain N=0..18446744073709551615;
pub total(view input:Words,end:N)->N {
  result:N:=0;for i in 0..end {result=result+N(input[i]);}return result;
}'''


class CountWords(unittest.TestCase):
    @contextmanager
    def project(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for path in HERE.glob('*.vive'):
                shutil.copy2(path, root / path.name)
            yield root, root / 'source.vive'

    def test_standalone_and_complete_source_graph_emit_both_routes(self):
        checked = check(STANDALONE, source_profile='readonly-bytes')
        export(checked, 'total')
        export(checked, 'total', calls='shared')
        with self.project() as (_, source):
            checked = load(source)
            self.assertFalse(checked.observation['resources'])
            self.assertEqual(len(checked.api()['functions']), 7)
            for entry in checked.api()['functions']:
                export(checked, entry)
                export(checked, entry, calls='shared')

    def test_unused_mixed_carriers_records_and_prototypes_remain_excluded(self):
        additions = [
            'unused(view input:Bytes)->Bool{return true;}',
            'record Box { value:N; }',
            'unused(view input:Words)->Words{return input;}',
            'sum Box { Saved(Words) }',
            'unused(view input:Words)->Bool{saved:Words:=input;return true;}',
            'unused(view input:Words)->Bool;',
            'unused(edit input:Words)->Bool{return true;}',
            'unused(view a:Words,view b:Words)->Bool{return true;}',
        ]
        for addition in additions:
            with self.subTest(addition=addition), self.assertRaises(Diagnostic):
                check(STANDALONE + addition, source_profile='readonly-bytes')
        with self.project() as (root, source):
            leaf = root / 'types.vive'
            leaf.write_text(leaf.read_text()+'record Box { value:Count; }')
            with self.assertRaises(Diagnostic):
                load(source)

    def test_unused_count_and_word_functions_share_the_gate(self):
        text = '''module separate;pub domain N=0..7;
        unused(view input:Words)->Bool{return true;}
        pub run(end:N)->N{last:N:=0;for i in 0..end {last=i;}return last;}'''
        check(text, source_profile='readonly-bytes')
        with self.assertRaises(Diagnostic):
            check(text + 'unused_raw()->N;', source_profile='readonly-bytes')

    def test_import_authority_is_rechecked_after_each_source_change(self):
        with self.project() as (root, source):
            original = load(source).api('total')
            paths = {
                'worker.vive': [('pub total(', 'total('), ('t.Value(input[i])', 't.Value(absent)')],
                'source.vive': [('import worker as w;', 'import worker as elsewhere;')],
                'types.vive': [('module types;', 'module types; import worker as cycle;')],
            }
            for name, edits in paths.items():
                path = root / name
                text = path.read_text()
                for old, new in edits:
                    with self.subTest(file=name, edit=old):
                        self.assertIn(old, text)
                        path.write_text(text.replace(old, new, 1))
                        with self.assertRaises(Diagnostic):
                            load(source)
                        path.write_text(text)
                        self.assertEqual(load(source).api('total'), original)

    def test_explicit_adoption_of_former_unused_count_refusal(self):
        from surface.tests.component.test_word_module_dag import WordModuleDAG
        with WordModuleDAG().project() as (root, source):
            path = root / 'types.vive'
            path.write_text(path.read_text()+
                'unused()->Word {for i in 0..Word(1) {} return Word(0);}')
            load(source)

    def test_index_and_zero_body_obligations_are_preserved(self):
        for old, new in [('result=result+N(input[i]);', 'i=i+1;'),
                         ('0..end', '0..0'),
                         ('return result;', 'return i;')]:
            text = STANDALONE.replace(old, new)
            if old == '0..end':
                text = text.replace('result=result+N(input[i]);', 'result=missing;')
            with self.subTest(text=text), self.assertRaises(Diagnostic):
                check(text, source_profile='readonly-bytes')


if __name__ == '__main__':
    unittest.main()
