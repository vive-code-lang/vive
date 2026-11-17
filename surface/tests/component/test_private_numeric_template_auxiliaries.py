"""Closed scalar auxiliary contracts stay separate from each fresh numeric binder."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load, parse

ROOT=Path(__file__).resolve().parents[3]
PACKET=ROOT/'surface/tests/inference/private-numeric-generics/auxiliary'
CASES=json.loads((PACKET/'CASES.json').read_text())


class PrivateNumericTemplateAuxiliaries(unittest.TestCase):
    def core_admits(self,checked,entry):
        with tempfile.TemporaryDirectory() as directory:
            for mode in ('inline','shared'):
                text,mapping=export(checked,entry,calls=mode)
                self.assertTrue(mapping)
                path=Path(directory)/(mode+'.vive');path.write_text(text)
                result=subprocess.run([ROOT/'core/.lake/build/bin/vive','check',path],
                                      capture_output=True,text=True,timeout=120)
                self.assertEqual(result.returncode,0,
                    'actual Core exit '+str(result.returncode)+'\n'+result.stdout+result.stderr)

    def test_frozen_programs_keep_exact_API_slots_discovery_and_both_Core_modes(self):
        contract=CASES['api_literal']
        expected=dict(contract,fingerprint=hashlib.sha256(json.dumps(contract,sort_keys=True,separators=(',',':')).encode()).hexdigest())
        for file in ('candidate.vive','concrete-control.vive'):
            with self.subTest(file=file):
                checked=load(PACKET/file)
                self.assertEqual(checked.api(),expected)
                self.assertEqual(checked.functions['inferred']['parameters'],[['flag','Bool']])
                # This ordinary helper has NO caller: discovery must learn its
                # Bool slot from the closed template argument, not caller type.
                self.assertEqual(checked.functions['inferred_unused']['parameters'],[['flag','Bool']])
                for entry in contract['functions']:self.core_admits(checked,entry)
                if file=='candidate.vive':
                    generated=[r for r in checked.functions.values() if 'template_instance' in r]
                    self.assertEqual(len(generated),3)
                    plans={(r['template_instance']['declaration'],r['template_instance']['argument']):r for r in generated}
                    self.assertEqual(set(plans),{('choose','Count'),('choose','Byte'),('adjust','Byte')})
                    for ty in ('Count','Byte'):
                        self.assertEqual(plans['choose',ty]['parameters'],
                                         [['condition','Bool'],['a',ty],['b',ty]])
                    self.assertEqual(plans['adjust','Byte']['parameters'],[['value','Byte'],['extra','Count']])
                    with self.assertRaises(Diagnostic) as caught:checked.api('choose')
                    self.assertEqual(caught.exception.code,'S_ENTRY')

    def test_four_frozen_negative_contracts_refuse_at_semantic_gates(self):
        self.assertEqual(len(CASES['negative_forecasts']),4)
        for row in CASES['negative_forecasts']:
            with self.subTest(file=row['file']),self.assertRaises(Diagnostic) as caught:
                load(PACKET/row['file'])
            self.assertEqual(caught.exception.code,row['code'])
            self.assertNotEqual(caught.exception.code,'S_SYNTAX')

    def test_zero_argument_and_auxiliary_only_result_context_remain_valid(self):
        prefix='module result_context; pub domain Byte=0..255; '
        for source in [
            'zero[T]()->T{return 0;} pub run()->Byte{return zero();}',
            'zero[T](flag:Bool)->T{if flag{return 0;}return 0;} pub run(flag:Bool)->Byte{return zero(flag);}',
        ]:
            with self.subTest(source=source):
                checked=load(PACKET/'candidate.vive',source=prefix+source)
                self.assertEqual(checked.functions['run']['result'],'Byte')
                generated=[r for r in checked.functions.values() if 'template_instance' in r]
                self.assertEqual(len(generated),1)
                self.assertEqual(generated[0]['template_instance']['argument'],'Byte')
        unresolved=prefix+'zero[T](flag:Bool)->T{return 0;} pub run(flag:Bool)->Byte{unused:=zero(flag);return 0;}'
        with self.assertRaises(Diagnostic) as caught:load(PACKET/'candidate.vive',source=unresolved)
        self.assertEqual(caught.exception.code,'S_INFERENCE')

    def test_public_modes_and_provider_template_boundaries_stay_closed(self):
        prefix='module excluded; pub domain Byte=0..255; '
        for declaration in [
            # Historical public row is adopted separately by public schemes.
            'choose[T](edit flag:Bool,a:T)->T{return a;}',
            'choose[T](take flag:Bool,a:T)->T{return a;}',
            'choose[T](view flag:Bool,a:T)->T{return a;}',
            'choose[T](flag:Bool,a:T)->T;',
            'choose[T](flag:Bool,a:T)->T=external;',
        ]:
            with self.subTest(declaration=declaration),self.assertRaises(Diagnostic) as caught:
                parse(prefix+declaration)
            self.assertEqual(caught.exception.code,'S_UNSUPPORTED')

    def test_old_all_T_only_header_refusal_has_explicit_separate_adoption(self):
        adoption=json.loads((PACKET/'ADOPTION.json').read_text())
        historical=adoption['historical']
        old=historical['prefix']+historical['signature']+' '+historical['body']
        fn=parse(old)['declarations'][-1]
        self.assertEqual([p['type']['name']['text'] for p in fn['params']],['N','T'])
        source='module numeric_templates; pub domain N=0..9; pub domain Byte=0..255; '+historical['signature']+' '+historical['body']+' pub run(a:N,b:Byte)->Byte{return max(a,b);}'
        checked=load(PACKET/'candidate.vive',source=source)
        self.assertEqual(checked.functions['run']['parameters'],[['a','N'],['b','Byte']])
        self.assertEqual(checked.functions['run']['result'],'Byte')
        self.core_admits(checked,'run')


if __name__=='__main__':unittest.main()
