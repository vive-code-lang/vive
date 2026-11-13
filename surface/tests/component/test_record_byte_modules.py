"""Source record module authority is separate from native record transport."""
from copy import deepcopy
from dataclasses import replace
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared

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
        self.assertIn('types.Spare',checked.records)
        self.assertNotIn('types.Spare',checked.api('snapshot').get('records',{}))
        for entry in ['snapshot','prefix','window','argument','counted','nested','narrow','decode']:
            for shared in [False,True]:
                text,mapping=emit_shared(checked,entry) if shared else Emitter(checked).program_export(entry)
                self.assertTrue(text)
                self.assertTrue(mapping)

    def test_source_record_signatures_remain_native_refusals(self):
        checked=load(self.path)
        for entry in ['leak','inspect','capture.capture','policy.pack']:
            for shared in [False,True]:
                with self.assertRaises(Diagnostic) as caught:
                    emit_shared(checked,entry) if shared else Emitter(checked).program_export(entry)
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

    def test_actual_Linked_record_partitions_and_graph_are_rechecked(self):
        saved={}
        def receive(*args,**kwargs):
            saved['parsed']=deepcopy(kwargs['parsed'])
            saved['profile']=kwargs.get('source_profile')
            return Checked(*args,**kwargs)
        with patch('surface.compiler.modules.Checked',side_effect=receive):
            checked=load(self.path)
        parsed=saved['parsed']
        parts=parsed.count_authority
        replay=Checked('',parsed=deepcopy(parsed),source_profile=saved['profile'])
        self.assertEqual(replay.api('snapshot'),checked.api('snapshot'))
        root=checked.module
        variants=[parts[:-1],(*parts,parts[0]),
            tuple(replace(p,records=frozenset()) if p.module=='types' else p for p in parts),
            tuple(replace(p,public=p.public|frozenset({'ghost'})) if p.module==root else p for p in parts),
            tuple(replace(p,aliases=(('bad','absent'),)) if p.module==root else p for p in parts),
            tuple(replace(p,aliases=(('cycle',root),)) if p.module=='types' else p for p in parts)]
        for authority in variants:
            altered=deepcopy(parsed)
            altered.count_authority=authority
            altered.records_approved=True
            with self.assertRaises(Diagnostic):
                Checked('',parsed=altered,source_profile=saved['profile'])


if __name__=='__main__':
    unittest.main()
