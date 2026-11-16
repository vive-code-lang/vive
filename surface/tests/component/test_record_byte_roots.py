"""Copyable record values do not store or extend an incoming byte capability."""
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.native import Diagnostic, check, export, load


HERE = Path(__file__).resolve().parents[1]/'records/byte-roots'


class RecordByteRoots(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.path = self.root/'source.vive'
        shutil.copy2(HERE/'source.vive', self.path)

    def reject(self, source, code):
        self.path.write_text(source)
        with self.assertRaises(Diagnostic) as caught:
            load(self.path)
        self.assertEqual(caught.exception.code, code)

    def test_scalar_wrappers_emit_both_modes_and_records_stay_Source_only(self):
        checked = load(self.path)
        for entry in ['snapshot','prefix','window','argument','counted','nested','narrow','decode']:
            for shared in [False,True]:
                text,mapping = export(checked, entry, calls='shared' if shared else 'inline')
                self.assertTrue(text)
                self.assertTrue(mapping)
        for entry in ['leak','inspect']:
            self.assertIn(entry,checked.api()['functions'])
            for shared in [False,True]:
                with self.assertRaises(Diagnostic) as caught:
                    export(checked, entry, calls='shared' if shared else 'inline')
                self.assertEqual(caught.exception.code,'S_ENTRY')

    def test_raw_prototypes_and_mixed_carriers_do_not_gain_permission(self):
        original = self.path.read_text()
        with self.assertRaises(Diagnostic) as caught:
            check('module raw;pub domain Byte=0..255;record R {value:Byte;} '
                'pub run(edit input:Bytes)->Byte {return Byte(0);}',source_profile='control')
        self.assertEqual(caught.exception.code,'S_VIEW')
        for addition in ['unused()->Word;',
                'unused(view input:Words)->Word {return Word(0);}',
                'unused(view input:host Order)->Word {return Word(0);}']:
            with self.subTest(addition=addition):
                self.reject(original+'\n'+addition, 'S_VIEW')

    def test_view_fields_cycles_and_oversized_layouts_still_refuse(self):
        original=self.path.read_text()
        self.reject(original+'\nrecord Bad {input:Bytes;}', 'S_TYPE')
        self.reject(original+'\nrecord Bad {child:Bad;}', 'S_TYPE')
        self.reject(original+'\nrecord Bad {'+''.join('v'+str(i)+':Word;' for i in range(257))+'}', 'S_LIMIT')

    def test_readonly_roots_and_distinct_nominal_records_remain_checked(self):
        original=self.path.read_text()
        self.reject(original.replace('return Header(Byte(input[0]),Byte(input[1]));',
            'input[0]=0;return Header(Byte(input[0]),Byte(input[1]));'),'S_VIEW')
        self.reject(original+'\nrecord Other {first:Byte;second:Byte;} '+
            'bad(header:Other)->Word {return pack(header);}','S_TYPE')

    def test_imported_record_source_is_adopted_but_prototypes_stay_excluded(self):
        module=self.path.read_text().replace('module byte_records;', 'module library;')
        (self.root/'library.vive').write_text(module)
        # S-RECORD-005 deliberately adopts the original S-RECORD-004 refusal.
        self.path.write_text('module client;import library as lib;'
            'pub run(edit input:Bytes)->lib.Word {return lib.snapshot(input);}')
        load(self.path)
        (self.root/'library.vive').write_text(module+'\nunused()->Word;')
        with self.assertRaises(Diagnostic) as caught:
            load(self.path)
        self.assertEqual(caught.exception.code,'S_VIEW')

    def test_record_inventory_tracks_actual_unused_declarations(self):
        original = self.path.read_text()
        previous = load(self.path)
        self.assertNotIn('byte_records.Ghost', previous.observation['records'])
        self.path.write_text(original + '\nrecord Ghost { value:Word; }')
        current = load(self.path)
        self.assertEqual(current.observation['records']['byte_records.Ghost'], [['value', 'byte_records.Word']])
        self.assertEqual(current.api('snapshot'), previous.api('snapshot'))
        self.reject(original + '\nrecord Ghost { value:Missing; }', 'S_TYPE')


if __name__=='__main__':
    unittest.main()
