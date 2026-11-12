"""Post-model regressions: operation constants contribute their actual upper bound."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import unittest
from unittest.mock import patch
from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.shared import emit_shared

ROOT=Path(__file__).resolve().parents[3];HERE=ROOT/'surface/tests/numeric/contextual-literals'


class ContextualLiterals(unittest.TestCase):
    def setUp(self):
        self.cases=json.loads((HERE/'CASES.json').read_text())
        self.source=(HERE/'candidate.vive').read_text()
        for name in ['Popen','run','check_output']:
            guard=patch.object(subprocess,name,side_effect=AssertionError('Source-only regression launched process'))
            guard.start();self.addCleanup(guard.stop)

    def test_ten_post_model_manual_cases_keep_zero_products_valid(self):
        rows=self.cases['cases'];self.assertEqual(len(rows),10)
        self.assertEqual([r['id'] for r in rows],['A0','A1','A10','AL1','P0','P1','P2','P4','PL0','PL2'])
        self.assertEqual([r['id'] for r in rows if r['expected']['status']=='ok'],['P0','PL0'])
        self.assertTrue(all(r['expected'].get('value',0)==0 for r in rows))

    def test_small_public_api_is_unchanged_and_does_not_advertise_operand_constant_domain(self):
        checked=Checked(self.source)
        for entry in ['add','add_left','product','product_left']:
            expected={'profile':'scalar-0','module':'contextual_literals','domains':{'Small':[0,10]},
                      'functions':{entry:{'parameters':[['n','Small']],'result':'Small'}}}
            expected['fingerprint']=hashlib.sha256(json.dumps(expected,sort_keys=True,separators=(',',':')).encode()).hexdigest()
            self.assertEqual(checked.api(entry),expected)

    def test_contextual_add_constants_cannot_elide_carry_guard_in_either_position(self):
        checked=Checked(self.source)
        for entry in ['add','add_left']:
            for style in ['inline','shared']:
                with self.subTest(entry=entry,style=style):
                    core,mapping=Emitter(checked).program_export(entry) if style=='inline' else emit_shared(checked,entry)
                    self.assertTrue(mapping)
                    additions=re.findall(r'(?m)^\s*add\s+(\S+)\s+(\S+)\s+(\S+)\s*$',core)
                    self.assertEqual(len(additions),1)
                    destination,left,right=additions[0]
                    self.assertRegex(core,r'(?m)^\s*le\s+(?:'+re.escape(left)+'|'+re.escape(right)+r')\s+'+re.escape(destination)+r'\s+else\s+')
                    self.assertRegex(core,r'(?m)^\s*le\s+'+re.escape(destination)+r'\s+10\s+else\s+')

    def test_contextual_product_constants_cannot_elide_high_word_in_either_position(self):
        checked=Checked(self.source)
        for entry in ['product','product_left']:
            for style in ['inline','shared']:
                with self.subTest(entry=entry,style=style):
                    core,mapping=Emitter(checked).program_export(entry) if style=='inline' else emit_shared(checked,entry)
                    self.assertTrue(mapping);self.assertIn('mulhi ',core)
                    self.assertTrue(all(1<=r['core_line']<=len(core.splitlines()) for r in mapping))

    def test_operation_exception_does_not_admit_storing_out_of_domain_literal(self):
        for body in ['return 18446744073709551615;',
                     'x:Small := 18446744073709551615; return n;',
                     'return Small(18446744073709551615);']:
            source='module stored; domain Small=0..10; pub run(n:Small)->Small{'+body+'}'
            with self.subTest(body=body),self.assertRaises(Diagnostic) as caught:Checked(source)
            self.assertEqual(caught.exception.code,'S_CONSTANT')


if __name__=='__main__':unittest.main()
