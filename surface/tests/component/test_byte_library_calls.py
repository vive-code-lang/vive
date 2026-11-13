"""Opt-in byte calls cannot acquire write, storage, escape or word authority."""
import unittest

from surface.tests.fixtures.providers import byte_interface as interface, BYTE_HERE as HERE, BYTE_PROVIDER as PROVIDER, byte_source as source

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Checked, Diagnostic, Emitter, Parser
from surface.compiler.shared import emit_shared


def library(data=None,enabled=True):
    return CoreLibrary(PROVIDER,interface() if data is None else data,
        experimental_word_outcomes=True,experimental_byte_views=enabled)


class ByteLibraryCalls(unittest.TestCase):
    def refusal(self,text,data=None):
        with self.assertRaises(Diagnostic):Checked(text,library(data))

    def test_normal_loader_stays_closed_and_internal_api_records_view_access(self):
        with self.assertRaises(Diagnostic):Checked(source(),library(enabled=False))
        checked=Checked(source(),library())
        plan=checked.externals['av1_sized_obu_header']
        self.assertEqual(plan.readonly_inputs,('input',))
        self.assertEqual(plan.success,('span','payload','kind'))
        self.assertEqual(plan.error,())
        api=checked.api('header')
        self.assertEqual(api['profile'],'scalar-0-internal-byte-views')
        self.assertEqual(api['functions']['header']['access'],{'input':'view'})

    def test_mismatched_provider_formal_names_have_an_actionable_diagnostic(self):
        text = source().replace('av1_sized_obu_header(view input:Bytes)->Header;',
                                'av1_sized_obu_header(view source:Bytes)->Header;')
        self.assertNotEqual(text, source())
        with self.assertRaises(Diagnostic) as caught:
            Checked(text, library())
        self.assertEqual(caught.exception.code, 'S_LIBRARY')
        self.assertIn("Source view parameter 'source'", caught.exception.message)
        self.assertIn("Core byte formal 'input'", caught.exception.message)
        self.assertNotIn('retain', caught.exception.message)

    def test_all_storage_and_call_forms_keep_one_typed_root_and_ordered_windows(self):
        checked=Checked(source(),library())
        for storage in ('ordinary','temporary','lazy'):
            for strategy in ('inline','shared'):
                for entry in ('header','via','window','ignore','repeated'):
                    with self.subTest(storage=storage,strategy=strategy,entry=entry):
                        opts=dict(temporary_outputs=storage!='ordinary',lazy_locals=storage=='lazy')
                        text,mapping=(Emitter(checked,**opts).program_export(entry) if strategy=='inline'
                                      else emit_shared(checked,entry,**opts))
                        self.assertTrue(mapping)
                        roots=[part.split(':')[0] for row in text.splitlines() if 'proc ' in row
                               for part in row.split() if part.endswith(':bytes')]
                        self.assertTrue(roots)
                        for row in text.splitlines():
                            if row.strip().startswith(('set ','drop ','move ')):
                                self.assertNotIn(row.split()[1],roots)
                        if entry=='window':
                            rows=text.splitlines()
                            sub=next(i for i,r in enumerate(rows) if r.strip().startswith('sub '))
                            call=next(i for i,r in enumerate(rows) if 'call av1_sized_obu_header ' in r)
                            self.assertTrue(any('bytes.len ' in r for r in rows[:sub]))
                            self.assertTrue(any(r.strip().startswith('le ') for r in rows[:sub]))
                            self.assertLess(sub,call)
                            self.assertIn('[',rows[call])

    def test_source_cannot_rebind_store_convert_return_or_escalate_the_view(self):
        replacements=[
            ('view input:Bytes','input:Bytes'),
            ('view input:Bytes','edit input:Bytes'),
            ('view input:Bytes','take input:Bytes'),
            ('pub header(view input:Bytes)->Header { return av1_sized_obu_header(input); }',
             'pub header(view input:Bytes)->Header { input=0; return av1_sized_obu_header(input); }'),
            ('pub header(view input:Bytes)->Header { return av1_sized_obu_header(input); }',
             'pub header(view input:Bytes)->Header { saved:=input; return av1_sized_obu_header(input); }'),
            ('return av1_sized_obu_header(input[first..last]);','saved:=input[first..last]; return av1_sized_obu_header(input);'),
            ('return av1_sized_obu_header(input[first..last]);','return helper(input[first..last]);'),
            ('return av1_sized_obu_header(input[first..last]);','return av1_sized_obu_header(input[0..2]);'),
            ('sum Header { Err, Ok(Span,Payload,Kind) }','sum Header { Err, Ok(Span,Payload,Bytes) }'),
            ('av1_sized_obu_header(view input:Bytes)->Header;','av1_sized_obu_header(view input:Bytes)->Bytes;'),
            ('return av1_sized_obu_header(input[first..last]);','return av1_sized_obu_header(first);'),
            ('pub header(view input:Bytes)','pub header(view input:Bytes,view other:Bytes)'),
            ('domain Span=2..2147483647;','resource Handle; domain Span=2..2147483647;'),
        ]
        for before,after in replacements:
            with self.subTest(after=after):
                self.assertIn(before,source());self.refusal(source().replace(before,after))

    def test_checked_provider_shapes_cannot_hide_writes_loans_outputs_or_generics(self):
        for defect in ('mutable','word','vacant','consumed','loan','loanAny','paired','generic','extra','output-view'):
            data=interface();p=data['procedures'][0];root=p['formals'][0]
            if defect=='mutable':root['ty']={'kind':'mutbytes'}
            elif defect=='word':root['ty']={'kind':'word'}
            elif defect=='vacant':root['entry']=False
            elif defect=='consumed':root['err']=False
            elif defect=='loan':root['loanFrom']='other'
            elif defect=='loanAny':root['loanFromAny']=['other']
            elif defect=='paired':root['pairedFrom']=['other']
            elif defect=='generic':p['params']=['T']
            elif defect=='extra':p['formals'].append({**root,'name':'other'})
            else:p['formals'][1]['ty']={'kind':'bytes'}
            with self.subTest(defect=defect):self.refusal(source(),data)

    def test_option_combinations_and_plain_word_domain_named_Bytes_remain_distinct(self):
        with self.assertRaises(ValueError):CoreLibrary(PROVIDER,interface(),experimental_byte_views=True)
        text='module legacy; domain Bytes=0..10; pub identity(n:Bytes)->Bytes{return n;}'
        checked=Checked(text)
        core,_=Emitter(checked).program_export('identity')
        self.assertNotIn(':bytes',core)
        self.assertEqual(checked.api()['profile'],'scalar-0')
        with self.assertRaises(Diagnostic):Parser(source()).parse()


if __name__=='__main__':unittest.main()
