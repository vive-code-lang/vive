"""Frozen named results preserve membership and expose complete word duties."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Diagnostic
from surface.compiler.operation_source import parse, elaborate, probe
from surface.compiler.operation_bodies import probe as legacy

ROOT=Path(__file__).resolve().parents[2]
HERE=ROOT/'surface/tests/operations/settlement/nested/source'

class OperationNamedResults(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        record=json.loads((ROOT/'docs/spec/results/surface-nested-operation-generation.json').read_text())
        cls.interface=json.loads(next(c['stdout'] for c in record['commands'] if c['label']=='baseline-provider-query'))
        cls.corpus=json.loads((HERE/'named/cases.json').read_text())
        cls.generation=(HERE/'named/generation.vive').read_text()

    def library(self,interface=None):
        return CoreLibrary(ROOT/'core/bench/resource/owned-read/protocol.vive',deepcopy(self.interface) if interface is None else interface)

    def rejected(self,source,code,interface=None):
        with self.assertRaises(Diagnostic) as error:probe(source,self.library(interface),source_name='named.vive')
        self.assertEqual(error.exception.code,code)
        self.assertEqual(error.exception.token.source,'named.vive')
        return error.exception

    def test_twenty_frozen_refusals(self):
        self.assertEqual(len(self.corpus['refusals']),20)
        for row in self.corpus['refusals']:
            with self.subTest(id=row['id']):self.rejected(row['source'],row['code'])

    def test_named_bindings_follow_header_order_not_return_order(self):
        for key in ('source','permuted','header_reordered'):
            unit=probe(self.corpus['positive'][key],self.library())
            expected=('slot','second','first') if key=='header_reordered' else tuple(self.corpus['named_order'])
            self.assertEqual(unit.plan.boundary.roles('ok'),expected)
            self.assertEqual(unit.plan.boundary.roles('err'),('slot',))
            self.assertEqual(unit.plan.result_words,expected[1:])
        a=probe(self.corpus['positive']['source'],self.library())
        b=probe(self.corpus['positive']['permuted'],self.library())
        self.assertEqual(a.plan.boundary,b.plan.boundary)

    def test_legacy_membership_including_provider_outputs_keeps_public_order(self):
        original=(HERE/'legacy-return.vive').read_text()
        sources=[original,original.replace('second, first','first, second'),
            'module settlement; finish = core.late_ack() { first := 1; return (done, first); }']
        for source in sources:
            with self.subTest(source=source):
                old=legacy(source,self.library(),syntax='continuation')
                new=probe(source,self.library())
                self.assertEqual(new.plan.boundary,old.plan.boundary)
                self.assertFalse(new.plan.result_words)
                self.assertNotIn('  move ',new.emit()[0])
        interface=deepcopy(self.interface)
        noop=deepcopy(next(p for p in interface['procedures'] if p['name']=='close_ready'))
        noop['name']='noop';noop['formals']=[f for f in noop['formals'] if f['name']=='slot']
        interface['procedures'].append(noop)
        nested=original.replace('return (second, first);','core.noop() both { return (second, first); }')
        self.assertEqual(probe(nested,self.library(interface)).plan.boundary.roles('ok'),('slot','first','second'))

    def test_full_width_word_transfer_and_source_maps_need_no_dummy_initialization(self):
        unit=probe(self.generation,self.library(),source_name='named.vive')
        self.assertEqual(unit.plan.boundary.roles('ok'),('slot','reused','following'))
        emitted,rows=unit.emit()
        self.assertNotIn('  set ',emitted.split('  call late_ack',1)[0])
        self.assertIn('  move ',emitted)
        lines=emitted.splitlines();authored=self.generation.splitlines();mapping={r['core_line']:r for r in rows}
        for i,line in enumerate(lines,1):
            if line.strip().startswith(('set ','move ')):
                row=mapping[i];origin=authored[row['line']-1][row['column']-1:]
                self.assertTrue(origin.startswith(('1,','0,','0);','value);')),origin)
                self.assertEqual(row['source'],'named.vive')

    def test_provider_order_and_unrelated_names_do_not_rename_results(self):
        expected=probe(self.generation,self.library()).plan.boundary
        interface=deepcopy(self.interface);interface['procedures'].reverse()
        for proc in interface['procedures']:proc['formals'].reverse()
        extra=deepcopy(next(p for p in interface['procedures'] if p['name']=='close_ready'))
        extra['name']='unrelated';next(f for f in extra['formals'] if f['name']=='ready')['name']='following'
        interface['procedures'].append(extra)
        ast=parse(self.generation)
        result=elaborate(ast,self.library(interface))
        self.assertEqual(result.plan.boundary.roles('ok'),expected.roles('ok'))
        # Reordering provider inputs is an actual contract change; it does not
        # justify inventing a fixed input order. The declared word outputs stay fixed.
        self.assertEqual(set(result.plan.boundary.roles('err')),set(expected.roles('err')))

    def test_retyped_word_and_added_duties_require_explicit_repairs(self):
        interface=deepcopy(self.interface)
        proc=next(p for p in interface['procedures'] if p['name']=='fixture_read_generation')
        word=next(f for f in proc['formals'] if f['name']=='value')
        # Copy an actual checked buffer type instead of inventing a schema.
        buffer=next(f for p in interface['procedures'] for f in p['formals'] if f['ty'].get('kind')=='buffer')
        word['ty']=deepcopy(buffer['ty'])
        self.rejected(self.generation,'S_TREE_RETURN',interface)
        interface=deepcopy(self.interface)
        ack=next(p for p in interface['procedures'] if p['name']=='late_ack')
        extra=deepcopy(next(f for f in ack['formals'] if f['name']=='done'));extra['name']='other';ack['formals'].append(extra)
        self.rejected(self.generation,'S_TREE_BIND',interface)
        source=self.generation.replace('core.recycle()','core.recycle(done:done)')
        self.rejected(source,'S_TREE_RETURN',interface)
        source=source.replace('following:value);','other, following:value);').replace('following:0);','other, following:0);')
        unit=probe(source,self.library(interface))
        self.assertEqual(unit.plan.boundary.roles('ok'),('slot','reused','following','other'))

    def test_words_require_explicit_call_roles_and_results_stay_vacant(self):
        interface=deepcopy(self.interface)
        proc=deepcopy(next(p for p in interface['procedures'] if p['name']=='fixture_read_generation'))
        proc['name']='consume_word'
        value=next(f for f in proc['formals'] if f['name']=='value');value.update(entry=True,ok=False,err=False)
        # Retain any resource roles from the reader; map them through normal checked inference.
        interface['procedures'].append(proc)
        source=self.generation.replace('core.close_ready() both {','core.consume_word() both { core.close_ready() both {').replace('following:value);','following:0); }')
        self.rejected(source,'S_TREE_BIND',interface)
        fixed=source.replace('core.consume_word()','core.consume_word(value:value)')
        self.assertEqual(probe(fixed,self.library(interface)).plan.boundary.roles('ok'),('slot','reused','following'))
        collision=self.generation.replace('core.fixture_read_generation()','core.fixture_read_generation(value:following)')
        self.rejected(collision,'S_TREE_BIND')

    def test_public_loader_stays_closed_and_research_mode_is_explicit(self):
        from surface.compiler.modules import load
        for name in ('inferred','explicit','generation','ambient'):
            with self.subTest(name=name),self.assertRaises(Diagnostic):load(HERE/'named'/f'{name}.vive',self.library())
        positional=(HERE/'generation.vive').read_text()
        self.rejected(positional,'S_TREE_RETURN')
        old=probe(positional,self.library(),result_mode='positional-control')
        self.assertEqual(old.plan.boundary.roles('ok'),('slot','result_0','result_1'))
        with self.assertRaises(Diagnostic):probe(self.generation,self.library(),result_mode='positional-control')

if __name__=='__main__':unittest.main()
