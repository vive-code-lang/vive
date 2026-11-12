"""Independent checked-shift Source contracts; no provider or target subprocesses."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Checked,Diagnostic,Emitter,Parser
from surface.compiler.modules import load
from surface.compiler.profiles import SourceProfile
from surface.compiler.shared import emit_shared
from surface.tests.component.test_helper_windows import checked as checked_bytes

ROOT=Path(__file__).resolve().parents[3];HERE=ROOT/'surface/tests/numeric/shifts'


class Shifts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases=json.loads((HERE/'CASES.json').read_text());cls.source=(HERE/'candidate.vive').read_text()

    def setUp(self):
        for name in ['Popen','run','check_output']:
            guard=patch.object(subprocess,name,side_effect=AssertionError('Source-only test launched process'))
            guard.start();self.addCleanup(guard.stop)
        guard=patch('surface.compiler.core_interface.read_projection',side_effect=AssertionError('Source-only test queried provider'))
        guard.start();self.addCleanup(guard.stop)

    def emit(self,checked,entry,style):
        return Emitter(checked).program_export(entry) if style=='inline' else emit_shared(checked,entry)

    def test_original_manual_count_loss_and_selected_domain_cases(self):
        rows=self.cases['behaviors'];self.assertEqual(len(rows),24);self.assertEqual(len({r['id'] for r in rows}),24)
        values={r['id']:r['expected'] for r in rows}
        for identity in ['S04-left-two-count63-loss','S06-left-zero-count64','S07-right-zero-count64',
                         'S08-left-count-upper-word','S09-right-count-upper-word','S19-outside-context-data-left-loss']:
            self.assertEqual(values[identity],{'status':'trap'})
        self.assertEqual(values['S15-literal-zero-has-internal-count-role'],{'status':'ok','value':2})
        self.assertEqual(values['S18-outside-context-data-right'],{'status':'ok','value':1})
        self.assertEqual(len(self.cases['host_composition']['rows']),6)

    def test_independent_count_api_and_private_input_facts_settle_from_typed_callers(self):
        checked=Checked(self.source);self.assertEqual(checked.api('left'),self.cases['api_left_literal'])
        self.assertEqual([t.root().name for t in checked.functions['shift'].parameter_types],['Word','Count'])
        explicit=Checked(self.source.replace('shift(data,bits)->Word','shift(data:Word,bits:Count)->Word'))
        for style in ['inline','shared']:self.assertEqual(self.emit(checked,'inferred',style)[0],self.emit(explicit,'inferred',style)[0])
        keep=checked.api('keep')
        self.assertEqual(keep['domains'],{'Positive':[2,17]})
        self.assertEqual(keep['functions']['keep']['parameters'],[['data','Positive']])

    def test_both_lowerers_admit_literal_roles_and_keep_bounded_maps(self):
        checked=Checked(self.source)
        for entry in self.cases['entries']:
            for style in ['inline','shared']:
                with self.subTest(entry=entry,style=style):
                    core,mapping=self.emit(checked,entry,style);self.assertTrue(mapping)
                    self.assertTrue(all(1<=r['core_line']<=len(core.splitlines()) for r in mapping))
                    if entry in ['left','small_left']:self.assertIn('shl ',core);self.assertIn('shr ',core)
                    if entry in ['right','positive_right']:self.assertIn('shr ',core)

    def test_frozen_count_inference_constant_and_nominal_refusals(self):
        for row in self.cases['refused']:
            with self.subTest(case=row['id']),self.assertRaises(Diagnostic) as caught:Checked(row['source_text'])
            self.assertEqual(caught.exception.code,row['proposed_code'])

    def test_explicit_count_anchors_direct_literal_U_and_constant_positive(self):
        for row in self.cases['source_only_controls']:
            with self.subTest(case=row['id']):
                checked=Checked(row['source_text'])
                for style in ['inline','shared']:
                    core,mapping=self.emit(checked,'run',style);self.assertTrue(mapping);self.assertTrue(core)

    def test_shift_precedence_association_longest_tokens_and_prefix_binding(self):
        def expression(text):
            source='module syntax; pub f(data:N,bits:C)->N{return '+text+';}'
            return Parser(source).parse()[2]['f'].body[0].children[0]
        node=expression('data + 1 << bits + 1 & 7');self.assertEqual(node.value,'&')
        shift=node.children[0];self.assertEqual(shift.value,'<<')
        self.assertEqual(shift.children[0].value,'+');self.assertEqual(shift.children[1].value,'+')
        node=expression('data << 1 >> 1');self.assertEqual(node.value,'>>');self.assertEqual(node.children[0].value,'<<')
        node=expression('!data << bits');self.assertEqual(node.value,'<<');self.assertEqual(node.children[0].kind,'not')
        node=expression('data >> bits == 0');self.assertEqual(node.value,'==');self.assertEqual(node.children[0].value,'>>')

    def test_normal_count_and_Bytes_endpoint_separators_remain_contextual(self):
        count='''module count; domain N=0..7; pub run(n:N)->N {
        total:N:=0; for i in 0..n >> 1 {total=total+1;} return total;}'''
        window='''module window; pub domain V=0..65535; pub sum Reply{Err,Ok(V)}
        read_first(view input:Bytes)->Reply;
        first(view input:Bytes)->Reply{return read_first(input);}
        pub run(view input:Bytes,n:V)->Reply{return first(input[0..n >> 1]);}'''
        controls=[Checked(count,source_profile=SourceProfile.READONLY_BYTES),checked_bytes(window)]
        for checked in controls:
            for style in ['inline','shared']:
                core,mapping=self.emit(checked,'run',style);self.assertTrue(mapping);self.assertIn('shr ',core)

    def test_inline_host_data_count_effects_and_public_capture_boundary(self):
        metadata=json.loads((ROOT/'surface/tests/host-fields/captures/provider-interface.json').read_text())
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)/'source.vive';path.write_text((HERE/'host.vive').read_text())
            library=CoreLibrary.for_source(ROOT/'surface/tests/host-fields/captures/provider.vive',deepcopy(metadata),Path(directory))
            checked=load(path,library,source_profile=SourceProfile.READONLY_BYTES)
            for entry in self.cases['host_composition']['entries']:
                api=checked.api(entry)
                self.assertEqual(api['domains'],{'Word':[0,'18446744073709551615']})
                self.assertEqual(api['functions'][entry],{'parameters':[['store',{'host':'Store'}],['n','Word']],
                    'result':'Word','access':{'store':'view'}})
                for style in ['inline','shared']:
                    core,mapping=self.emit(checked,entry,style);self.assertTrue(mapping);self.assertIn('clear ',core)
                    for field in ['Store.child','Store.rows','Row.value']:self.assertEqual(core.count(field),1)
                    for field in ['Store.mirrors','Twin.value']:self.assertEqual(core.count(field),0 if entry=='literal' else 1)


if __name__=='__main__':unittest.main()
