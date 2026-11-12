"""Frozen bitwise Source contracts; no compiler/provider subprocesses."""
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

ROOT=Path(__file__).resolve().parents[3];HERE=ROOT/'surface/tests/numeric/bitwise'


class Bitwise(unittest.TestCase):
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

    def test_original_manual_masks_and_guard_histories_are_frozen(self):
        rows=self.cases['behaviors'];self.assertEqual(len(rows),30);self.assertEqual(len({r['id'] for r in rows}),30)
        self.assertEqual([r['expected']['value'] for r in rows[:3]],[36,189,153])
        values={r['id']:r['expected'] for r in rows}
        for identity in ['B21-xor-intermediate-cannot-cancel','B23-and-intermediate-cannot-recover',
                         'B25-zero-and-is-eager','B26-upper-or-is-eager']:
            self.assertEqual(values[identity],{'status':'trap'})
        self.assertEqual(values['B29-arithmetic-before-mask'],{'status':'ok','value':0})
        self.assertEqual(values['B30-three-bitwise-tiers'],{'status':'ok','value':7})
        self.assertEqual(len(self.cases['host_composition']['rows']),6)

    def test_selected_api_and_private_inference_keep_existing_numeric_contracts(self):
        checked=Checked(self.source);self.assertEqual(checked.api('bits_and'),self.cases['api_bits_and_literal'])
        self.assertEqual([t.root().name for t in checked.functions['mask'].parameter_types],['Word','Word'])
        explicit=Checked(self.source.replace('mask(a,b)->Word','mask(a:Word,b:Word)->Word'))
        for style in ['inline','shared']:self.assertEqual(self.emit(checked,'bits_and',style)[0],self.emit(explicit,'bits_and',style)[0])

    def test_both_lowerers_and_maps_cover_all_frozen_entries(self):
        checked=Checked(self.source)
        for entry in self.cases['entries']:
            for style in ['inline','shared']:
                with self.subTest(entry=entry,style=style):
                    core,mapping=self.emit(checked,entry,style);self.assertTrue(mapping)
                    self.assertTrue(all(1<=r['core_line']<=len(core.splitlines()) for r in mapping))
                    if entry in ['bits_and','bits_or','bits_xor']:
                        self.assertIn({'bits_and':'and ','bits_or':'or ','bits_xor':'xor '}[entry],core)
                        self.assertNotIn('mulhi ',core)

    def test_precedence_association_and_longest_logical_tokens(self):
        def expression(text):
            source='module syntax; domain N=0..17; pub f(a:N,b:N,c:N)->Bool{return '+text+';}'
            return Parser(source).parse()[2]['f'].body[0].children[0]
        value=expression('a | b ^ c & 1');self.assertEqual(value.value,'|')
        self.assertEqual(value.children[1].value,'^');self.assertEqual(value.children[1].children[1].value,'&')
        value=expression('a + 1 & 3');self.assertEqual(value.value,'&');self.assertEqual(value.children[0].value,'+')
        value=expression('a ^ b ^ c');self.assertEqual(value.value,'^');self.assertEqual(value.children[0].value,'^')
        value=expression('a & b == 0 && true || false');self.assertEqual(value.value,'||')
        self.assertEqual(value.children[0].value,'&&');self.assertEqual(value.children[0].children[0].value,'==')
        self.assertEqual(value.children[0].children[0].children[0].value,'&')

    def test_frozen_type_constant_inference_and_deferred_operator_refusals(self):
        for row in self.cases['refused']+self.cases['deferred_controls']:
            if row['id']=='D01-shift-remains-deferred':
                # Deliberate shift-contract adoption; immutable original CASES stays S_SYNTAX.
                checked=Checked(row['source_text'])
                for style in ['inline','shared']:self.assertTrue(self.emit(checked,'run',style)[1])
                continue
            with self.subTest(case=row['id']),self.assertRaises(Diagnostic) as caught:Checked(row['source_text'])
            self.assertEqual(caught.exception.code,row['proposed_code'])

    def test_source_only_constants_grouping_and_contextual_count_endpoint(self):
        for row in self.cases['source_only_controls']:
            text=row.get('source_text') or (HERE/row['source']).read_text()
            checked=Checked(text,source_profile=SourceProfile.READONLY_BYTES) if 'profile' in row else Checked(text)
            for style in ['inline','shared']:
                with self.subTest(case=row['id'],style=style):
                    core,mapping=self.emit(checked,'run',style);self.assertTrue(mapping);self.assertTrue(core)

    def test_normal_bytes_window_endpoint_uses_bitwise_expression_without_new_value_range(self):
        # Separate pre-implementation informed Source-only normal Bytes control;
        # not part of the thirty arithmetic or six native host histories.
        text='''module byte_mask; pub domain V=0..65535;
        pub sum Reply { Err, Ok(V) }
        read_first(view input:Bytes)->Reply;
        first(view input:Bytes)->Reply{return read_first(input);}
        pub run(view input:Bytes,n:V)->Reply{return first(input[0..n & 3]);}'''
        checked=checked_bytes(text)
        self.assertEqual(checked.api('run')['profile'],'scalar-0-readonly-bytes')
        for style in ['inline','shared']:
            core,mapping=self.emit(checked,'run',style);self.assertTrue(mapping)
            self.assertIn('and ',core);self.assertIn('call ',core)

    def test_inline_host_operands_keep_capture_order_and_public_root_authority(self):
        metadata=json.loads((ROOT/'surface/tests/host-fields/captures/provider-interface.json').read_text())
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)/'source.vive';path.write_text((HERE/'host.vive').read_text())
            library=CoreLibrary.for_source(ROOT/'surface/tests/host-fields/captures/provider.vive',deepcopy(metadata),Path(directory))
            checked=load(path,library,source_profile=SourceProfile.READONLY_BYTES)
            for entry,shape in self.cases['host_composition']['entries'].items():
                api=checked.api(entry)
                self.assertEqual(api['functions'][entry],{'parameters':[['store',{'host':'Store'}],['n','Word']],
                    'result':shape['result'],'access':{'store':'view'}})
                self.assertEqual([h['name'] for h in api['hosts']],['Store','Row','Twin'])
                for style in ['inline','shared']:
                    core,mapping=self.emit(checked,entry,style);self.assertTrue(mapping);self.assertIn('clear ',core)
                    for field in ['Store.child','Store.mirrors','Twin.value']:self.assertEqual(core.count(field),1)
                    for field in ['Store.rows','Row.value']:self.assertEqual(core.count(field),0 if entry.startswith('eager_') else 1)


    def test_post_review_informed_prefix_ast_keeps_existing_unary_binding(self):
        # Added after Root's private implementation review, not an original
        # thirty-case/six-host oracle. Parsing only: Bool bitwise remains invalid.
        source='module prefix; pub f(a:Bool,b:Bool)->Bool{return !a & b;}'
        node=Parser(source).parse()[2]['f'].body[0].children[0]
        self.assertEqual(node.value,'&')
        self.assertEqual(node.children[0].kind,'not')
        self.assertEqual(node.children[0].children[0].value,'a')


if __name__=='__main__':unittest.main()
