"""Source custody holdouts over independent checked-declaration shapes."""
import json
import unittest

from surface.tests.fixtures.providers import owner_interface as interface, OWNED as HERE, OWNER_PREFIX as PREFIX

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Checked, Diagnostic


def check(source, data=None):
    return Checked(source, CoreLibrary(HERE/'library.vive',data or interface()))


class Owned(unittest.TestCase):
    def test_frozen_source_refusals(self):
        for case in json.loads((HERE/'rejections.json').read_text())['cases']:
            if case['id'] == 'owner-loop':
                continue  # Historical unsupported case is explicitly promoted below.
            with self.subTest(case=case['id']):
                with self.assertRaises(Diagnostic) as caught:
                    check(case['source'])
                self.assertEqual(caught.exception.code, case['diagnostic'])

    def test_historical_empty_owner_loop_is_now_admitted(self):
        case = next(c for c in json.loads((HERE/'rejections.json').read_text())['cases']
                    if c['id'] == 'owner-loop')
        check(case['source'])  # Preserve the exact old source and historical refusal record.

    def test_short_circuit_cannot_hide_consumption(self):
        source = PREFIX + '''pub run()->Result[Done,Code]{
          match open_owner(){Err(e)=>{return Err(e);} Ok(h)=>{
            closed := false && close_owner(h)? == 0;
            return Ok(0);
          }} }'''
        with self.assertRaises(Diagnostic) as caught:
            check(source)
        self.assertEqual(caught.exception.code,'S_RESOURCE')
        self.assertIn('short-circuit',str(caught.exception))

    def test_assignment_cannot_replace_an_owner(self):
        source = PREFIX + '''pub run()->Result[Done,Code]{match open_owner(){
          Err(e)=>{return Err(e);} Ok(h)=>{h=0;return close_owner(h);}}}'''
        with self.assertRaises(Diagnostic) as caught:
            check(source)
        self.assertEqual(caught.exception.code,'S_RESOURCE')

    def test_closed_branch_can_return_while_other_branch_retains(self):
        check(PREFIX + '''pub run(flag:Bool)->Result[Done,Code]{
          match open_owner(){Err(e)=>{return Err(e);} Ok(h)=>{
            if flag { return close_owner(h); }
            return close_owner(h);
          }} }''')

    def test_opaque_record_flag_is_not_disposal_permission(self):
        data = interface(); data['nominals'][0]['resource'] = False
        check((HERE/'program.vive').read_text(),data)
        data['nominals'][0]['constructible'] = True
        with self.assertRaises(Diagnostic) as caught:
            check((HERE/'program.vive').read_text(),data)
        self.assertEqual(caught.exception.code,'S_LIBRARY')

    def test_refusing_finalizer_is_not_total_consumption(self):
        data = interface(); data['procedures'][2]['formals'][0]['err'] = True
        with self.assertRaises(Diagnostic) as caught:
            check((HERE/'program.vive').read_text(),data)
        self.assertEqual(caught.exception.code,'S_LIBRARY')

    def test_finalizer_is_selected_explicitly(self):
        source = (HERE/'program.vive').read_text().replace('using close_owner;','using read_owner;')
        with self.assertRaises(Diagnostic) as caught:
            check(source)
        self.assertEqual(caught.exception.code,'S_RESOURCE')

    def test_helper_cannot_conceal_a_second_live_owner(self):
        helper = '''helper()->Result[Done,Code]{match open_owner(){
          Err(e)=>{return Err(e);} Ok(h)=>{return close_owner(h);}}}'''
        source = PREFIX + helper + '''pub run()->Result[Done,Code]{match open_owner(){
          Err(e)=>{return Err(e);} Ok(h)=>{x:=helper();return close_owner(h);}}}'''
        with self.assertRaises(Diagnostic) as caught:
            check(source)
        self.assertEqual(caught.exception.code,'S_RESOURCE')


if __name__ == '__main__':
    unittest.main()
