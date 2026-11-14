"""Independent full-word Source contracts; actual tools/runtime replay is separate."""
from contextlib import contextmanager
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Checked, Diagnostic, Emitter, compile_source
from surface.compiler.modules import load
from surface.compiler.operation_lexical_source import parse as parse_operation
from surface.compiler.profiles import SourceProfile
from surface.compiler.shared import emit_shared
from surface.tools import context

ROOT=Path(__file__).resolve().parents[3]
HERE=ROOT/'surface/tests/numeric/full-word'
U=18446744073709551615


class FullWordDomains(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases=json.loads((HERE/'CASES.json').read_text())
        cls.source=(HERE/'candidate.vive').read_text()

    def setUp(self):
        for name in ('Popen','run','check_output'):
            guard=patch.object(subprocess,name,side_effect=AssertionError('Source-only test launched process'))
            guard.start();self.addCleanup(guard.stop)
        guard=patch('surface.compiler.core_interface.read_projection',side_effect=AssertionError('Source-only test queried provider'))
        guard.start();self.addCleanup(guard.stop)

    def test_manual_case_count_and_independent_adversarial_arithmetic_forecasts(self):
        rows=self.cases['behaviors'];self.assertEqual(len(rows),34)
        self.assertEqual(len({r['id'] for r in rows}),34)
        values={r['id']:r['expected'] for r in rows}
        for identity in ['A13-add-carry','A14-add-carry-zero','A17-product-high-low-zero',
                         'A18-product-high-low-one','A24-cancellation-cannot-rescue','A26-zero-cannot-rescue']:
            self.assertEqual(values[identity],{'status':'trap'})
        self.assertEqual(values['A19-product-fitting-near-upper'],{'status':'ok','value':'18446744065119617025'})
        self.assertEqual(values['A34-maximum-constant'],{'status':'ok','value':str(U)})
        self.assertEqual(len(self.cases['captured_cleanup']['rows']),4)

    def test_internal_domains_remain_exact_python_integers_and_private_inference_is_nominal(self):
        checked=Checked(self.source)
        self.assertEqual(checked.domains['Word'],(0,U))
        self.assertEqual(checked.domains['Positive'],(2,U))
        self.assertEqual(checked.domains['Bridge'],(9007199254740992,9223372036854775808))
        self.assertIs(type(checked.domains['Word'][1]),int)
        self.assertEqual(checked.functions['bump'].parameter_types[0].root().name,'Word')
        explicit=Checked(self.source.replace('bump(n)->Word','bump(n:Word)->Word'))
        for style in ['inline','shared']:
            left=Emitter(checked).program_export('inferred') if style=='inline' else emit_shared(checked,'inferred')
            right=Emitter(explicit).program_export('inferred') if style=='inline' else emit_shared(explicit,'inferred')
            self.assertEqual(left[0],right[0])

    def test_selected_api_fingerprint_is_computed_after_exact_wire_encoding(self):
        checked=Checked(self.source)
        api=checked.api('identity')
        self.assertEqual(api,self.cases['api_identity_literal'])
        contract={key:value for key,value in api.items() if key!='fingerprint'}
        self.assertEqual(api['fingerprint'],hashlib.sha256(json.dumps(contract,sort_keys=True,separators=(',',':')).encode()).hexdigest())
        self.assertIsInstance(api['domains']['Word'][1],str)
        self.assertIs(type(api['domains']['Word'][0]),int)
        self.assertNotIn('Bridge',api['domains'])

    def test_semantic_emitter_accepts_exact_python_u64_without_json_string_coercion(self):
        for number in [4294967296,9007199254740991,9007199254740992,9007199254740993,9223372036854775808,U]:
            with self.subTest(number=number):
                core,mapping,api=compile_source(self.source,'identity',[number])
                self.assertIn(str(number),core);self.assertTrue(mapping)
                self.assertEqual(set(api['functions']),set(self.cases['entries']))
                self.assertEqual(api['functions']['identity'],self.cases['api_identity_literal']['functions']['identity'])
                self.assertEqual(api['domains'],{'Word':[0,str(U)],'Positive':[2,str(U)],
                    'Bridge':['9007199254740992','9223372036854775808']})
        for invalid in [-1,U+1,True,1.0,str(U),'42']:
            with self.subTest(invalid=invalid),self.assertRaises(Diagnostic) as caught:
                compile_source(self.source,'identity',[invalid])
            self.assertEqual(caught.exception.code,'S_INPUT')

    def test_both_lowerers_keep_bounded_source_maps_and_required_word_instructions(self):
        checked=Checked(self.source)
        for entry in self.cases['entries']:
            for style in ['inline','shared']:
                with self.subTest(entry=entry,style=style):
                    core,mapping=Emitter(checked).program_export(entry) if style=='inline' else emit_shared(checked,entry)
                    self.assertTrue(mapping)
                    self.assertTrue(all(1<=r['core_line']<=len(core.splitlines()) for r in mapping))
                    if entry in ['product','zero_after']:self.assertIn('mulhi ',core)
                    if entry in ['add','cancellation','inferred']:self.assertIn('add ',core)

    def test_frozen_refusal_categories_preserve_constant_intermediate_failures(self):
        for row in self.cases['refused']:
            with self.subTest(case=row['id']),self.assertRaises(Diagnostic) as caught:
                Checked(row['source_text'])
            # #412 admits the original N02 domain; the unchanged module still has no function.
            expected = 'S_ENTRY' if row['id'] == 'N02-negative-domain' else row['proposed_code']
            self.assertEqual(caught.exception.code, expected)

    def test_full_word_counts_and_raw_operation_literal_fences_are_separate(self):
        # #389 deliberately admits this old control in the normal count profile.
        source = (HERE/'count-limit.vive').read_text()
        Checked(source, source_profile=SourceProfile.READONLY_BYTES)
        with self.assertRaises(Diagnostic) as caught:
            Checked(source, source_profile=SourceProfile.CONTROL)
        self.assertEqual(caught.exception.code,'S_UNSUPPORTED')
        source=(ROOT/'surface/tests/operations/whole_read/lexical/source/selector.vive').read_text()
        self.assertEqual(parse_operation(source.replace('value:0','value:4294967295')).literals,{'value':4294967295})
        with self.assertRaises(Diagnostic) as caught:parse_operation(source.replace('value:0','value:4294967296'))
        self.assertEqual(caught.exception.code,'S_LEX_WORD')

    def test_existing_captured_host_cleanup_composes_without_new_public_authority(self):
        interface=json.loads((ROOT/'surface/tests/host-fields/captures/provider-interface.json').read_text())
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)/'source.vive';path.write_text((HERE/'captured.vive').read_text())
            library=CoreLibrary.for_source(ROOT/'surface/tests/host-fields/captures/provider.vive',deepcopy(interface),Path(directory))
            checked=load(path,library,source_profile=SourceProfile.READONLY_BYTES)
            api=checked.api('run')
            self.assertEqual(api['domains'],{'Word':[0,str(U)]})
            self.assertEqual(api['functions']['run']['parameters'],[['store',{'host':'Store'}],['n','Word']])
            self.assertEqual([h['name'] for h in api['hosts']],['Store','Row','Twin'])
            for style in ['inline','shared']:
                core,mapping=Emitter(checked).program_export('run') if style=='inline' else emit_shared(checked,'run')
                self.assertEqual(core.count('Store.rows'),1);self.assertIn('clear ',core);self.assertTrue(mapping)


if __name__=='__main__':unittest.main()
