"""Source record module authority is separate from native record transport."""
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load


HERE=Path(__file__).resolve().parents[1]/'records/byte-modules'


class RecordByteModules(unittest.TestCase):
    def setUp(self):
        directory=tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root=Path(directory.name)
        for path in HERE.rglob('*.vive'):
            target=self.root/path.relative_to(HERE)
            target.parent.mkdir(parents=True,exist_ok=True)
            shutil.copy2(path,target)
        self.path=self.root/'source.vive'

    def refuse(self,file,addition,code):
        target=self.root/file
        target.write_text(target.read_text()+'\n'+addition)
        with self.assertRaises(Diagnostic) as caught:
            load(self.path)
        self.assertEqual(caught.exception.code,code)

    def test_shared_records_value_module_and_stdlib_emit_both_routes(self):
        checked=load(self.path)
        self.assertIn('types.Spare',checked.observation['records'])
        self.assertNotIn('types.Spare',checked.api('snapshot').get('records',{}))
        for entry in ['snapshot','prefix','window','argument','counted','nested','narrow','decode']:
            for shared in [False,True]:
                text,mapping=export(checked, entry, calls='shared' if shared else 'inline')
                self.assertTrue(text)
                self.assertTrue(mapping)

    def test_source_record_signatures_remain_native_refusals(self):
        checked=load(self.path)
        for entry in ['leak','inspect','capture.capture','policy.pack']:
            for shared in [False,True]:
                with self.assertRaises(Diagnostic) as caught:
                    export(checked, entry, calls='shared' if shared else 'inline')
                self.assertEqual(caught.exception.code,'S_ENTRY')

    def test_cross_module_nested_layouts_do_not_gain_permission(self):
        self.refuse('source.vive','record Foreign {header:t.Header;}','S_TYPE')

    def test_borrowed_record_fields_stay_forbidden(self):
        self.refuse('types.vive','record Bad {input:Bytes;}','S_TYPE')

    def test_identical_shape_does_not_convert_nominal_records(self):
        with (self.root/'types.vive').open('a') as stream:
            stream.write('\npub record Other {first:Byte;second:Byte;}\n')
        self.refuse('source.vive','bad()->t.Word {return p.pack(t.Other(1,2));}','S_TYPE')

    def test_prototype_and_forwarding_still_require_separate_profiles(self):
        original=self.path.read_text()
        for addition in ['unused()->t.Word;','pub alias=c.capture();']:
            self.path.write_text(original)
            self.refuse('source.vive',addition,'S_VIEW')

    def test_unused_mixed_carriers_are_checked(self):
        original=self.path.read_text()
        for addition in ['unused(view input:Words)->t.Word {return t.Word(0);}',
                         'unused(view input:host Order)->t.Word {return t.Word(0);}']:
            self.path.write_text(original)
            self.refuse('source.vive',addition,'S_VIEW')

    def test_record_declarations_and_imports_are_reloaded_after_edits(self):
        original = load(self.path).api('snapshot')
        changes = [
            ('types.vive', 'pub record Header', 'record Header'),
            ('types.vive', 'pub record Header', 'pub record Other'),
            ('types.vive', 'module types;', 'module types; import capture as cycle;'),
            ('source.vive', 'import capture as c;', 'import capture as wrong;'),
        ]
        for filename, old, new in changes:
            path = self.root / filename
            text = path.read_text()
            with self.subTest(edit=old, replacement=new):
                self.assertIn(old, text)
                path.write_text(text.replace(old, new, 1))
                with self.assertRaises(Diagnostic):
                    load(self.path)
                path.write_text(text)
                self.assertEqual(load(self.path).api('snapshot'), original)


if __name__=='__main__':
    unittest.main()
