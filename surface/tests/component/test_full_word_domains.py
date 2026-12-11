"""Independent full-word Source contracts; actual tools/runtime replay is separate."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from surface.tests.native import Diagnostic, Provider, check, compile_source, export, load
from surface.tests.fixtures.operations import operation_contract, source_unit

ROOT=Path(__file__).resolve().parents[3]
HERE=ROOT/'surface/tests/numeric/full-word'
U=18446744073709551615


class FullWordDomains(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases=json.loads((HERE/'CASES.json').read_text())
        cls.source=(HERE/'candidate.vive').read_text()

    def setUp(self):
        guard=patch('surface.tools.core_interface.read_projection',side_effect=AssertionError('unexpected provider query'))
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

    def test_native_domains_and_private_inference_preserve_full_width_values(self):
        checked=check(self.source)
        domains = checked.observation['domains']
        self.assertEqual(domains['Word'], [0,str(U)])
        self.assertEqual(domains['Positive'], [2,str(U)])
        self.assertEqual(domains['Bridge'], ['9007199254740992','9223372036854775808'])
        self.assertEqual(checked.functions['bump']['parameters'][0][1], 'Word')
        explicit=check(self.source.replace('bump(n)->Word','bump(n:Word)->Word'))
        for style in ['inline','shared']:
            left=export(checked, 'inferred', calls=style)
            right=export(explicit, 'inferred', calls=style)
            self.assertEqual(left[0],right[0])

    def test_selected_api_fingerprint_is_computed_after_exact_wire_encoding(self):
        checked=check(self.source)
        api=checked.api('identity')
        self.assertEqual(api,self.cases['api_identity_literal'])
        contract={key:value for key,value in api.items() if key!='fingerprint'}
        self.assertEqual(api['fingerprint'],hashlib.sha256(json.dumps(contract,sort_keys=True,separators=(',',':')).encode()).hexdigest())
        self.assertIsInstance(api['domains']['Word'][1],str)
        self.assertIs(type(api['domains']['Word'][0]),int)
        self.assertNotIn('Bridge',api['domains'])

    def test_selected_api_cli_preserves_frozen_stdout_bytes(self):
        result = subprocess.run([ROOT / 'surface/vive', 'api', HERE / 'candidate.vive',
                                 '--entry', 'identity'], capture_output=True, check=True)
        expected = json.dumps(self.cases['api_identity_literal'], sort_keys=True) + '\n'
        self.assertEqual(result.stdout, expected.encode('ascii'))
        self.assertEqual(result.stderr, b'')

    def test_emitter_transports_exact_u64_through_the_native_wire(self):
        for number in [4294967296,9007199254740991,9007199254740992,9007199254740993,9223372036854775808,U]:
            with self.subTest(number=number):
                core,mapping,api=compile_source(self.source,'identity',[number])
                self.assertIn(str(number),core);self.assertTrue(mapping)
                self.assertEqual(set(api['functions']),set(self.cases['entries']))
                self.assertEqual(api['functions']['identity'],self.cases['api_identity_literal']['functions']['identity'])
                self.assertEqual(api['domains'],{'Word':[0,str(U)],'Positive':[2,str(U)],
                    'Bridge':['9007199254740992','9223372036854775808']})
        self.assertIn(str(U),compile_source(self.source,'identity',[str(U)])[0])
        for invalid in [-1,U+1,True,1.5,'42']:
            with self.subTest(invalid=invalid),self.assertRaises(Diagnostic) as caught:
                compile_source(self.source,'identity',[invalid])
            self.assertEqual(caught.exception.code,'S_INPUT')

    def test_both_lowerers_keep_bounded_source_maps_and_required_word_instructions(self):
        checked=check(self.source)
        for entry in self.cases['entries']:
            for style in ['inline','shared']:
                with self.subTest(entry=entry,style=style):
                    core,mapping=export(checked, entry, calls=style)
                    self.assertTrue(mapping)
                    self.assertTrue(all(1<=r['core_line']<=len(core.splitlines()) for r in mapping))
                    if entry in ['product','zero_after']:self.assertIn('mulhi ',core)
                    if entry in ['add','cancellation','inferred']:self.assertIn('add ',core)

    def test_product_bound_follows_immutable_aliases(self):
        source = f"""module bounds;
            pub domain Word=0..{U};
            pub work(base:Word,n:Word,scale:Word)->Word {{
                delta := {U} - base;
                available := delta;
                q := available / scale;
                bound := q;
                if n > bound {{ return 0; }}
                p := n * scale;
                product := p;
                return base + product;
            }}"""
        core, _ = export(check(source), 'work', calls='shared')
        self.assertNotIn('mulhi ', core)
        mutated = source.replace('bound := q;', f'bound := q; bound = {U};')
        core, _ = export(check(mutated), 'work', calls='shared')
        self.assertIn('mulhi ', core)

    def test_frozen_refusal_categories_preserve_constant_intermediate_failures(self):
        for row in self.cases['refused']:
            with self.subTest(case=row['id']),self.assertRaises(Diagnostic) as caught:
                check(row['source_text'])
            # #412 admits the original N02 domain; the unchanged module still has no function.
            expected = 'S_ENTRY' if row['id'] == 'N02-negative-domain' else row['proposed_code']
            self.assertEqual(caught.exception.code, expected)

    def test_full_word_counts_and_raw_operation_literal_fences_are_separate(self):
        # #389 deliberately admits this old control in the normal count profile.
        source = (HERE/'count-limit.vive').read_text()
        check(source, source_profile='readonly-bytes')
        with self.assertRaises(Diagnostic) as caught:
            check(source, source_profile='control')
        self.assertEqual(caught.exception.code,'S_UNSUPPORTED')
        source=(ROOT/'surface/tests/operations/whole_read/lexical/source/selector.vive').read_text()
        record=json.loads((ROOT/'docs/research/results/operation-lexical-source-selector.json').read_text())
        interface=json.loads(next(c['stdout'] for c in record['commands'] if c['label']=='baseline-query'))
        provider=Provider(ROOT/'core/bench/resource/owned-read/protocol.vive',interface)
        unit=source_unit(source.replace('value:0','value:4294967295'),provider)
        self.assertEqual(operation_contract(unit,'finish')['bound_literals'],{'value':4294967295})
        with self.assertRaises(Diagnostic) as caught:source_unit(source.replace('value:0','value:4294967296'),provider)
        self.assertEqual(caught.exception.code,'S_LEX_WORD')

    def test_existing_captured_host_cleanup_composes_without_new_public_authority(self):
        interface=json.loads((ROOT/'surface/tests/host-fields/captures/provider-interface.json').read_text())
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)/'source.vive';path.write_text((HERE/'captured.vive').read_text())
            library=Provider.for_source(ROOT/'surface/tests/host-fields/captures/provider.vive',deepcopy(interface),Path(directory))
            checked=load(path,library,source_profile='readonly-bytes')
            api=checked.api('run')
            self.assertEqual(api['domains'],{'Word':[0,str(U)]})
            self.assertEqual(api['functions']['run']['parameters'],[['store',{'host':'Store'}],['n','Word']])
            self.assertEqual([h['name'] for h in api['hosts']],['Store','Row','Twin'])
            for style in ['inline','shared']:
                core,mapping=export(checked, 'run', calls=style)
                self.assertEqual(core.count('Store.rows'),1);self.assertIn('clear ',core);self.assertTrue(mapping)


if __name__=='__main__':unittest.main()
