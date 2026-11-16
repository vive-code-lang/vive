"""Opt-in byte calls cannot acquire write, storage, escape or word authority."""
import unittest

from surface.tests.fixtures.providers import byte_interface as interface, BYTE_HERE as HERE, BYTE_PROVIDER as PROVIDER, byte_source as source

from surface.tests.native import Diagnostic, Provider, check, export


def library(data=None,enabled=True):
    return Provider(PROVIDER,interface() if data is None else data,
        experimental_word_outcomes=True,experimental_byte_views=enabled)


class ByteLibraryCalls(unittest.TestCase):
    def refusal(self,text,data=None):
        with self.assertRaises(Diagnostic):check(text,library(data))

    def test_normal_loader_stays_closed_and_internal_api_records_view_access(self):
        with self.assertRaises(Diagnostic):check(source(),library(enabled=False))
        checked=check(source(),library())
        plan=checked.observation['providers']['av1_sized_obu_header']
        formals=plan['formals']
        self.assertEqual([formals[i]['name'] for i in plan['inputs']], ['input'])
        self.assertEqual([formals[i]['name'] for i in plan['ok']['outputs']], ['span','payload','kind'])
        self.assertEqual(plan['err']['outputs'], [])
        api=checked.api('header')
        self.assertEqual(api['profile'],'scalar-0-internal-byte-views')
        self.assertEqual(api['functions']['header']['access'],{'input':'view'})

    def test_mismatched_provider_formal_names_have_an_actionable_diagnostic(self):
        text = source().replace('av1_sized_obu_header(view input:Bytes)->Header;',
                                'av1_sized_obu_header(view source:Bytes)->Header;')
        self.assertNotEqual(text, source())
        with self.assertRaises(Diagnostic) as caught:
            check(text, library())
        self.assertEqual(caught.exception.code, 'S_LIBRARY')
        self.assertIn("Source view parameter 'source'", caught.exception.message)
        self.assertIn("Core byte formal 'input'", caught.exception.message)
        self.assertNotIn('retain', caught.exception.message)

    def test_all_storage_and_call_forms_keep_one_typed_root_and_ordered_windows(self):
        checked=check(source(),library())
        for storage in ('ordinary','temporary','lazy'):
            for strategy in ('inline','shared'):
                for entry in ('header','via','window','ignore','repeated'):
                    with self.subTest(storage=storage,strategy=strategy,entry=entry):
                        opts=dict(temporary_outputs=storage!='ordinary',lazy_locals=storage=='lazy')
                        text,mapping=export(checked, entry, calls=strategy, **opts)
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
                            actual=rows[call].split()[2]
                            child=[row.split() for row in rows[sub+1:call] if row.strip().startswith('bytes.window ')]
                            if child:
                                self.assertEqual(len(child),1)
                                self.assertEqual(child[0][1],actual)
                                self.assertEqual(child[0][4],rows[sub].split()[1])
                            else:
                                self.assertIn('[',actual)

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
        with self.assertRaises((Diagnostic, RuntimeError)):
            check(source(), Provider(PROVIDER,interface(),experimental_byte_views=True))
        text='module legacy; domain Bytes=0..10; pub identity(n:Bytes)->Bytes{return n;}'
        checked=check(text)
        core,_=export(checked, 'identity')
        self.assertNotIn(':bytes',core)
        self.assertEqual(checked.api()['profile'],'scalar-0')
        with self.assertRaises(Diagnostic):check(source(), source_profile='control')


if __name__=='__main__':unittest.main()
