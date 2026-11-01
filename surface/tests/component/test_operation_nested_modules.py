"""Internal module integration must preserve public privacy and fresh checking."""
from copy import deepcopy
from pathlib import Path
import tempfile
import unittest

from surface.compiler.frontend import Diagnostic, Emitter, Token
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.modules import Graph, load
from surface.compiler.operation_source import probe
from surface.compiler.operation_units import emit_unit
from surface.tools.context import describe
from scripts.spec_grammar import Grammar
from surface.tests.component import test_operation_nested_compatibility as compatibility


class OperationNestedModules(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        compatibility.OperationNestedCompatibility.setUpClass()
        cls.control=compatibility.OperationNestedCompatibility()

    def prepared(self, directory, source=None):
        path=Path(directory)/'client.vive';path.write_text(self.control.source if source is None else source)
        library=self.control.library()
        return path,CoreLibrary(library.path,library.interface,directory)

    def test_opt_in_module_emits_qualified_core_and_preserves_private_contract(self):
        with tempfile.TemporaryDirectory() as directory:
            path,library=self.prepared(directory)
            checked=load(path,library,experimental_nested=True)
            control=probe(path.read_text(),library,source_name='client.vive',result_mode='scoped-row')
            self.assertEqual(emit_unit(checked,'finish'),control.emit())
            contract=checked.operation_contract('finish')
            self.assertTrue(contract['experimental']);self.assertFalse(contract['public'])
            self.assertEqual(contract['admission'],'experimental-private-nested-continuation')
            self.assertEqual(contract['ordinary_exits'],{'ok':['slot','observed','late'],'err':['slot','both']})
            context=describe(checked,'finish',())['functions']['finish']
            self.assertIn('fixture_choice() both',context['declaration'])
            self.assertEqual(context['bound_literals'],{'value':0})
            self.assertTrue(context['experimental'])
            self.assertEqual(checked.api()['functions'],{})

    def test_reference_grammar_accepts_the_frozen_public_corpus(self):
        import json
        root=Path(__file__).resolve().parents[3]
        directory=root/'surface/tests/operations/settlement/nested/source/integration'
        grammar=Grammar((root/'surface/spec/grammar.ebnf').read_text())
        for case in json.loads((directory/'public-cases.json').read_text())['positive']:
            with self.subTest(case=case['id']):
                self.assertTrue(grammar.accepts((directory/case['source']).read_text()))
        self.assertTrue(grammar.accepts('module names; pub both()->Bool { return true; }'))

    def test_default_loader_admits_private_unit_but_host_routes_remain_closed(self):
        with tempfile.TemporaryDirectory() as directory:
            path,library=self.prepared(directory)
            checked=load(path,library)
            contract=checked.operation_contract('finish')
            self.assertNotIn('experimental',contract)
            self.assertEqual(contract['admission'],'private-nested-operation-continuation')
            self.assertEqual(contract['source_form'],'continuation')
            self.assertEqual(emit_unit(checked,'finish'),
                             emit_unit(load(path,library,experimental_nested=True),'finish'))
            for action in (lambda:checked.api('finish'),lambda:Emitter(checked).program_export('finish'),
                           lambda:Emitter(checked).program('finish',[])):
                with self.assertRaises(Diagnostic) as caught:action()
                self.assertEqual(caught.exception.code,'S_ENTRY')
            with self.assertRaises(Diagnostic) as caught:emit_unit(checked,'missing')
            self.assertEqual(caught.exception.code,'S_OPERATION')

    def test_standalone_private_scope_and_explicit_import_precedence_stay_closed(self):
        additions=['pub '+self.control.source.split(';',1)[1].lstrip(),
                   'domain Small = 0..4; '+self.control.source.split(';',1)[1],
                   self.control.source.split(';',1)[1]+' pub extra()->Bool { return true; }',
                   'import dependency as core; '+self.control.source.split(';',1)[1]]
        for body in additions:
            with self.subTest(body=body),tempfile.TemporaryDirectory() as directory:
                path,library=self.prepared(directory,'module completion; '+body)
                (Path(directory)/'dependency.vive').write_text('module dependency; pub target_first()->Bool { return true; }')
                with self.assertRaises(Diagnostic) as caught:load(path,library,experimental_nested=True)
                self.assertEqual(caught.exception.code,'S_BODY_SCOPE')
        with tempfile.TemporaryDirectory() as directory:
            path,_=self.prepared(directory)
            with self.assertRaises(Diagnostic) as caught:load(path,experimental_nested=True)
            self.assertEqual(caught.exception.code,'S_LIBRARY')

    def test_imported_nested_body_cannot_acquire_public_visibility(self):
        with tempfile.TemporaryDirectory() as directory:
            path,library=self.prepared(directory)
            path.rename(Path(directory)/'completion.vive')
            path.write_text('module root; import completion as c; pub main()->Bool { return true; }')
            with self.assertRaises(Diagnostic) as caught:load(path,library,experimental_nested=True)
            self.assertEqual(caught.exception.code,'S_OPERATION')

    def test_source_drift_and_new_provider_duties_cannot_reuse_prior_admission(self):
        with tempfile.TemporaryDirectory() as directory:
            path,library=self.prepared(directory)
            graph=Graph(path,experimental_nested=True);root=graph.read(graph.entry,Token('',1,1))
            path.write_text(path.read_text().replace('777','778'))
            with self.assertRaises(Diagnostic) as caught:graph.check(root,library)
            self.assertEqual(caught.exception.code,'S_STALE')
            metadata=deepcopy(library.interface)
            helper=next(p for p in metadata['procedures'] if p['name']=='fixture_choice')
            helper['formals'].append(dict(name='extra',ty={'kind':'word'},entry=False,ok=True,err=True,loanFrom=None))
            changed=self.control.library(metadata)
            with self.assertRaises(Diagnostic) as caught:load(path,changed,experimental_nested=True)
            self.assertEqual(caught.exception.code,'S_TREE_RETURN')

    def test_enabling_internal_flag_does_not_relabel_existing_flat_programs(self):
        for case in self.control.legacy['positive']:
            with self.subTest(case=case['id']),tempfile.TemporaryDirectory() as directory:
                path,library=self.prepared(directory,case['source'])
                old=load(path,library);new=load(path,library,experimental_nested=True)
                self.assertEqual(emit_unit(old,'finish'),emit_unit(new,'finish'))
                self.assertEqual(old.operation_contract('finish'),new.operation_contract('finish'))

    def test_context_distinguishes_semantic_result_fields_from_plain_words(self):
        prefix='module completion; finish = core.close_ready() { '
        sources=(prefix+'return (second:11, first:7); }',
                 prefix+'return (first:7, second:11); }')
        contracts=[]
        for source in sources:
            with tempfile.TemporaryDirectory() as directory:
                path,library=self.prepared(directory,source)
                checked=load(path,library,experimental_nested=True)
                contract=checked.operation_contract('finish')
                self.assertEqual(contract['result_fields'],['first','second'])
                self.assertEqual(contract['ordinary_exits']['ok'],['slot','first','second'])
                self.assertEqual(describe(checked,'finish')['functions']['finish']['result_fields'],
                                 ['first','second'])
                contracts.append(contract)
        self.assertEqual(contracts[0],contracts[1])
        source=('module completion; finish = core.fixture_choice() { local := 1; '
                'fixture_choice() both { return(local); } }')
        with tempfile.TemporaryDirectory() as directory:
            path,library=self.prepared(directory,source)
            contract=load(path,library,experimental_nested=True).operation_contract('finish')
            self.assertEqual(contract['result_fields'],[])
            self.assertEqual(contract['ordinary_exits']['ok'],['slot','local'])


if __name__=='__main__':unittest.main()
