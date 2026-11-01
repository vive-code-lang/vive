"""Provider-independent body parsing shares syntax without public admission."""
from copy import deepcopy
import json
import unittest
from unittest.mock import patch

from surface.compiler.frontend import Diagnostic, Parser
from surface.compiler.operation_bodies import elaborate as flat_elaborate, parse_branches, raw_word
from surface.compiler.operation_source import elaborate, from_branches, probe
from surface.tests.component import test_operation_nested_compatibility as compatibility

HERE=compatibility.HERE


class OperationSharedBodyParser(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        compatibility.OperationNestedCompatibility.setUpClass()
        cls.control=compatibility.OperationNestedCompatibility()
        cls.corpus=json.loads((HERE/'parser-cases.json').read_text())

    def parsed(self, source):
        p=Parser(source,allow_imports=True,source_name='client.vive')
        p.take('module');module=p.reference().text;p.take(';')
        name=p.name();p.take('=');target=p.reference();p.take('(');literals={}
        if p.token.text!=')':
            while True:
                formal=p.name();p.take(':');literals[formal.text]=raw_word(p)
                if not p.accept(','):break
        p.take(')');branches=parse_branches(p,name,allow_nested=True)
        return p,module,name,target,literals,branches

    def test_flat_controls_keep_the_original_parser_representation_and_checker(self):
        for case in self.control.legacy['positive']:
            p,module,name,target,literals,branches=self.parsed(case['source'])
            self.assertEqual(p.token.text,'<eof>')
            self.assertFalse(branches.has_nested)
            legacy=Parser(case['source'],allow_imports=True)
            legacy.pos=next(i for i,t in enumerate(legacy.tokens) if t.text in ('{','else'))
            old=parse_branches(legacy,name)
            self.assertEqual(branches.arms,old.arms)
            checked=flat_elaborate(module,name,target,literals,branches,self.control.library())
            current=elaborate(from_branches(module,name,target,literals,branches),self.control.library())
            self.assertEqual(current.plan.boundary,checked.plan.boundary)

    def test_scoped_corpus_lowers_identically_without_a_second_parse(self):
        # Existing controls supply checked structural metadata independently of parsing.
        from surface.tests.component.test_operation_provider_scope import OperationProviderScope
        OperationProviderScope.setUpClass();scope=OperationProviderScope()
        for relative in self.corpus['scoped_sources']:
            source=(HERE/relative).read_text()
            p,module,name,target,literals,branches=self.parsed(source+self.corpus['trailing_declaration'])
            self.assertEqual(p.token.text,'next')
            self.assertEqual(branches.end.text,'}')
            library=self.control.library() if relative=='literal-exchange.vive' else scope.library()
            if relative.endswith('ambient.vive'):
                # Add exactly the read-only helper, as in the separately executed ambient receiver.
                interface=deepcopy(library.interface)
                root=deepcopy(next(x for x in interface['procedures'] if x['name']=='close_ready')['formals'][0])
                interface['procedures'].append(dict(name='fixture_measure_root',params=[],keyParams=[],orderParams=[],formals=[root,
                    dict(name='size',ty={'kind':'word'},entry=False,ok=True,err=True,loanFrom=None)]))
                from surface.compiler.core_calls import CoreLibrary
                library=CoreLibrary(library.path,interface)
            shared=elaborate(from_branches(module,name,target,literals,branches),library)
            direct=probe(source,library,source_name='client.vive',result_mode='scoped-row')
            with self.subTest(source=relative):
                self.assertEqual(shared.emit(),direct.emit())
                self.assertEqual(shared.contract(),direct.contract())

    def test_old_twenty_six_refusals_keep_exact_codes_and_lines_with_extended_parser(self):
        from surface.compiler.operation_bodies import probe as legacy_probe
        base=(compatibility.COMPOSITION/self.control.legacy['base']).read_text()
        def extended(*args, **kwargs):return parse_branches(*args,**kwargs,allow_nested=True)
        with patch('surface.compiler.operation_bodies.parse_branches',side_effect=extended):
            for case in self.control.legacy['negative']:
                source=base.replace(case['old'],case['new'])
                with self.subTest(case=case['id']),self.assertRaises(Diagnostic) as caught:
                    legacy_probe(source,self.control.library(),source_name='client.vive',syntax='continuation')
                self.assertEqual((caught.exception.code,caught.exception.token.line),(case['code'],case['line']))

    def test_parse_limits_precede_provider_lookup_or_shared_branch_expansion(self):
        body='return ();'
        for _ in range(34):body='inspect() both { '+body+' }'
        for source in ('finish { '+body+' }','finish { '+' '.join('n'+str(i)+' := 0;' for i in range(256))+' return (answer:0); }'):
            p=Parser(source);name=p.name()
            with self.assertRaises(Diagnostic) as caught:parse_branches(p,name,allow_nested=True)
            self.assertEqual(caught.exception.code,'S_LIMIT')

    def test_named_fields_are_canonical_before_provider_elaboration(self):
        p=Parser(self.corpus['named_results']['source']);name=p.name()
        branches=parse_branches(p,name,allow_nested=True)
        target=Parser('core.close_ready',allow_imports=True).reference()
        tree=from_branches('ordering',name,target,{},branches)
        self.assertEqual([t.text for t in tree.result_words],self.corpus['named_results']['canonical_words'])
        self.assertTrue(branches.has_nested)

    def test_both_shares_syntax_and_keeps_explicit_policy_errors(self):
        p=Parser('finish { inspect() both { return (); } }');name=p.name()
        branches=parse_branches(p,name,allow_nested=True)
        call=branches.tree_arms['ok'][0]
        self.assertIs(call['ok'],call['err'])
        for source in self.corpus['nested_policy_refusals']:
            p=Parser(source);name=p.name()
            with self.assertRaises(Diagnostic) as caught:parse_branches(p,name,allow_nested=True)
            self.assertEqual(caught.exception.code,'S_BODY_POLICY')

    def test_default_parser_remains_closed_and_reelaboration_is_fresh(self):
        source=self.control.source
        p,module,name,target,literals,branches=self.parsed(source)
        before=deepcopy(branches)
        first=elaborate(from_branches(module,name,target,literals,branches),self.control.library())
        second=elaborate(from_branches(module,name,target,literals,branches),self.control.library())
        self.assertEqual(branches,before);self.assertEqual(first.emit(),second.emit())
        self.assertIsNot(first.plan.slots[0],second.plan.slots[0])
        p=Parser('finish { inspect() both { return (); } }');name=p.name()
        with self.assertRaises(Diagnostic):parse_branches(p,name)


if __name__=='__main__':unittest.main()
