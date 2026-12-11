"""Independent checked-shift cases, checked through the native Surface frontend."""
from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest
from surface.tools.native_frontend import request
from surface.tests.native import Diagnostic, Provider, check, declarations, export, load
from surface.tests.component.test_helper_windows import checked as checked_bytes

ROOT=Path(__file__).resolve().parents[3];HERE=ROOT/'surface/tests/numeric/shifts'


class Shifts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases=json.loads((HERE/'CASES.json').read_text());cls.source=(HERE/'candidate.vive').read_text()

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
        checked=check(self.source);self.assertEqual(checked.api('left'),self.cases['api_left_literal'])
        self.assertEqual([ty for _, ty in checked.functions['shift']['parameters']],['Word','Count'])
        explicit=check(self.source.replace('shift(data,bits)->Word','shift(data:Word,bits:Count)->Word'))
        for style in ['inline','shared']:self.assertEqual(export(checked,'inferred',calls=style)[0],export(explicit,'inferred',calls=style)[0])
        keep=checked.api('keep')
        self.assertEqual(keep['domains'],{'Positive':[2,17]})
        self.assertEqual(keep['functions']['keep']['parameters'],[['data','Positive']])

    def test_both_lowerers_admit_literal_roles_and_keep_bounded_maps(self):
        checked=check(self.source)
        for entry in self.cases['entries']:
            for style in ['inline','shared']:
                with self.subTest(entry=entry,style=style):
                    core,mapping=export(checked,entry,calls=style);self.assertTrue(mapping)
                    self.assertTrue(all(1<=r['core_line']<=len(core.splitlines()) for r in mapping))
                    if entry in ['left','small_left']:self.assertIn('shl ',core);self.assertIn('shr ',core)
                    if entry in ['right','positive_right']:self.assertIn('shr ',core)

    def test_checked_count_limit_uses_the_data_width(self):
        program = check("""module widths;
            pub down(x:u8,k:word)->u8 => x >> (k & 63);
            pub up(x:u16,k:u8)->u16 => x << k;
            pub signed(x:i8,k:word)->i8 => x >> k;
            pub wide(x:u8)->word => word(x) >> 8;
        """)
        for entry, args, value in [('down',[128,71],1), ('down',[0,8],None),
                                   ('up',[1,15],32768), ('up',[0,16],None),
                                   ('signed',[-2,7],-1), ('signed',[-2,8],None),
                                   ('wide',[128],0)]:
            result = request('run', **program.fields, entry=entry, inputs=args)
            want = {'status': 'trap'} if value is None else {'status': 'ok', 'value': value}
            self.assertEqual(result['observation'], want)
        with self.assertRaises(Diagnostic) as caught:
            check('module widths; pub bad()->u32 => 0 << 32;')
        self.assertEqual(caught.exception.code, 'S_CONSTANT')

    def test_fixed_width_wrap_follows_specialization_and_preserves_earlier_checks(self):
        program = check("""module wrapped;
            end_bits[T](x:T)->T => 255 +% 1;
            pub byte(x:u8)->u8 => end_bits(x);
            pub half(x:u16)->u16 => end_bits(x);
            pub signed(x:i8,k:word)->i8 => x >>% k;
            pub low(x:u16,k:word)->u16 => x <<% k;
            pub before(x:i8,y:i8)->i8 => -x +% y;
        """)
        for entry, args, value in [('byte',[0],0), ('half',[0],256),
                                   ('signed',[-128,9],-64), ('low',[65535,17],65534),
                                   ('before',[-127,1],-128), ('before',[-128,1],None)]:
            result = request('run', **program.fields, entry=entry, inputs=args)
            want = {'status': 'trap'} if value is None else {'status': 'ok', 'value': value}
            self.assertEqual(result['observation'], want)

    def test_masked_shifts_agree_on_folded_and_runtime_values(self):
        program = check("""module masked;
            pub domain Word = 0..18446744073709551615;
            pub domain Count = 0..127;
            shift(x,k)->Word { return x <<% k; }
            pub left(x:Word,k:Count)->Word { return shift(x,k); }
            pub right(x:Word,k:Count)->Word { return x >>% k; }
            pub folded()->Word { return 9223372036854775812 <<% 66; }
        """)
        for entry, inputs, expected in [
            ('left', ['9223372036854775812', 66], 16),
            ('folded', [], 16),
            ('right', [16, 66], 4),
        ]:
            with self.subTest(entry=entry):
                result = request('run', **program.fields, entry=entry, inputs=inputs)
                self.assertEqual(result['observation'], {'status': 'ok', 'value': expected})
        with self.assertRaises(Diagnostic) as caught:
            check('module narrow; pub domain N=0..255; pub f(x:N)->N { return x <<% 1; }')
        self.assertEqual(caught.exception.code, 'S_TYPE')

    def test_mask_keeps_the_count_domain_check_before_shifting(self):
        program = check("""module mask_range;
            pub domain W = 0..18446744073709551615;
            pub domain K = 1..127;
            pub shifted(x:W,b:K)->W { return x >> (b & 63); }
        """)
        for count, expected in [(64, {'status': 'trap'}), (65, {'status': 'ok', 'value': 4})]:
            result = request('run', **program.fields, entry='shifted', inputs=[8, count])
            self.assertEqual(result['observation'], expected)

    def test_frozen_count_inference_constant_and_nominal_refusals(self):
        for row in self.cases['refused']:
            with self.subTest(case=row['id']):
                with self.assertRaises(Diagnostic) as caught:
                    check(row['source_text'])
                self.assertEqual(caught.exception.code, row['proposed_code'])

    def test_explicit_count_anchors_direct_literal_U_and_constant_positive(self):
        for row in self.cases['source_only_controls']:
            with self.subTest(case=row['id']):
                checked=check(row['source_text'])
                for style in ['inline','shared']:
                    core,mapping=export(checked,'run',calls=style);self.assertTrue(mapping);self.assertTrue(core)

    def test_shift_precedence_association_longest_tokens_and_prefix_binding(self):
        def expression(text):
            source='module syntax; pub f(data:N,bits:C)->N{return '+text+';}'
            return declarations(source)['f']['body']['statements'][0]['value']
        node=expression('data + 1 << bits + 1 & 7');self.assertEqual(node['op']['text'],'&')
        shift=node['lhs'];self.assertEqual(shift['op']['text'],'<<')
        self.assertEqual(shift['lhs']['op']['text'],'+');self.assertEqual(shift['rhs']['op']['text'],'+')
        node=expression('data << 1 >> 1');self.assertEqual(node['op']['text'],'>>');self.assertEqual(node['lhs']['op']['text'],'<<')
        node=expression('!data << bits');self.assertEqual(node['op']['text'],'<<');self.assertEqual(node['lhs']['op']['text'],'!')
        node=expression('data >> bits == 0');self.assertEqual(node['op']['text'],'==');self.assertEqual(node['lhs']['op']['text'],'>>')

    def test_normal_count_and_Bytes_endpoint_separators_remain_contextual(self):
        count='''module count; domain N=0..7; pub run(n:N)->N {
        total:N:=0; for i in 0..n >> 1 {total=total+1;} return total;}'''
        window='''module window; pub domain V=0..65535; pub sum Reply{Err,Ok(V)}
        read_first(view input:Bytes)->Reply;
        first(view input:Bytes)->Reply{return read_first(input);}
        pub run(view input:Bytes,n:V)->Reply{return first(input[0..n >> 1]);}'''
        controls=[check(count,source_profile='readonly-bytes'),checked_bytes(window)]
        for checked in controls:
            for style in ['inline','shared']:
                core,mapping=export(checked,'run',calls=style);self.assertTrue(mapping);self.assertIn('shr ',core)

    def test_inline_host_data_count_effects_and_public_capture_boundary(self):
        metadata=json.loads((ROOT/'surface/tests/host-fields/captures/provider-interface.json').read_text())
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)/'source.vive';path.write_text((HERE/'host.vive').read_text())
            library=Provider.for_source(ROOT/'surface/tests/host-fields/captures/provider.vive',deepcopy(metadata),Path(directory))
            checked=load(path,library,source_profile='readonly-bytes')
            for entry in self.cases['host_composition']['entries']:
                api=checked.api(entry)
                self.assertEqual(api['domains'],{'Word':[0,'18446744073709551615']})
                self.assertEqual(api['functions'][entry],{'parameters':[['store',{'host':'Store'}],['n','Word']],
                    'result':'Word','access':{'store':'view'}})
                for style in ['inline','shared']:
                    core,mapping=export(checked,entry,calls=style);self.assertTrue(mapping);self.assertIn('clear ',core)
                    for field in ['Store.child','Store.rows','Row.value']:self.assertEqual(core.count(field),1)
                    for field in ['Store.mirrors','Twin.value']:self.assertEqual(core.count(field),0 if entry=='literal' else 1)


if __name__=='__main__':unittest.main()
