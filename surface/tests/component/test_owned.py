"""Source custody holdouts over independent checked-declaration shapes."""
from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from compiler.core_calls import CoreLibrary
from compiler.frontend import Checked, Diagnostic

HERE = Path(__file__).parents[1]/'resources/owned'
PREFIX = (HERE/'program.vive').read_text().split('sum Report')[0]


def interface():
    def formal(name, ty, occupancy):
        return dict(name=name, ty=ty, loanFrom=None, **dict(zip(('entry','ok','err'),occupancy)))
    ty = {'kind':'nominal','name':'ExitResource','arguments':[]}
    procedures = []
    for name, occupancy in [('open_owner',(False,True,False)),('read_owner',(True,True,True)),('close_owner',(True,False,False))]:
        procedures.append(dict(name=name,params=[],keyParams=[],orderParams=[],formals=[
            formal('owner',ty,occupancy),formal('data',{'kind':'word'},(False,True,True))]))
    return dict(procedures=procedures,nominals=[dict(name='ExitResource',params=[],resource=True,hostOwned=False,constructible=False)])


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
