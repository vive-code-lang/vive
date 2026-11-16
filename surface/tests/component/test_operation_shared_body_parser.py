"""Operation declarations keep their own spans and provider-independent parse tree."""
import json
import unittest

from surface.tests.native import Diagnostic, parse
from surface.tests.fixtures.operations import NestedOperations, ScopedOperations, Unit, NESTED, COMPOSITION


class OperationSharedBodyParser(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.control=NestedOperations()
        cls.corpus=json.loads((NESTED/'parser-cases.json').read_text())

    def test_flat_controls_keep_the_authored_body_and_private_contract(self):
        for case in self.control.legacy['positive']:
            with self.subTest(case=case['id']):
                parsed=parse(case['source']+self.corpus['trailing_declaration'])
                first, second=parsed['declarations']
                self.assertEqual(first['body']['kind'],'operation')
                self.assertEqual(first['span'][-1]['text'],'}')
                self.assertEqual(second['name']['text'],'next')
                self.assertEqual(self.control.unit(case['source']).contract()['admission'],
                                 'private-operation-continuation')

    def test_scoped_sources_keep_the_original_declaration_and_locations(self):
        scope=ScopedOperations()
        for relative in self.corpus['scoped_sources']:
            path=NESTED/relative
            source=path.read_text()
            if 'ambient' in relative:
                data=json.loads((COMPOSITION.parents[3]/'docs/spec/results/surface-operation-ambient-plan.json').read_text())
                interface=json.loads(next(c['stdout'] for c in data['commands'] if c['label']=='baseline-provider-query'))
                library=scope.library(interface)
            else:
                library=self.control.library() if path.name=='literal-exchange.vive' else scope.library()
            with self.subTest(source=relative):
                tree=parse(source)
                self.assertEqual(tree['declarations'][0]['body']['kind'],'operation')
                core, rows=Unit(source,library).emit()
                self.assertTrue(all(1<=r['line']<=len(source.splitlines()) for r in rows))
                self.assertEqual({r['core_line'] for r in rows},
                                 {i for i,line in enumerate(core.splitlines(),1) if line and not line.startswith('import ')})

    def test_twenty_six_flat_refusals_keep_exact_codes_and_lines(self):
        base=(COMPOSITION/self.control.legacy['base']).read_text()
        for case in self.control.legacy['negative']:
            with self.subTest(case=case['id']),self.assertRaises(Diagnostic) as caught:
                self.control.unit(base.replace(case['old'],case['new']))
            self.assertEqual((caught.exception.code,caught.exception.token.line),(case['code'],case['line']))

    def test_named_destination_order_and_both_policies(self):
        source=self.corpus['named_results']['source'].replace('finish','module m; finish = core.close_ready()',1)
        unit=self.control.unit(source)
        self.assertEqual(unit.contract()['result_fields'],self.corpus['named_results']['canonical_words'])
        for fragment in self.corpus['nested_policy_refusals']:
            with self.subTest(source=fragment),self.assertRaises(Diagnostic) as caught:
                self.control.unit(fragment.replace('finish','module m; finish=core.close_ready()',1))
            self.assertEqual(caught.exception.code,'S_BODY_POLICY')

    def test_provider_changes_after_parse_reject_missing_callee(self):
        source=self.control.source
        parsed=parse(source)
        self.assertTrue(self.control.unit().emit()[1])
        interface=dict(self.control.interface,procedures=[p for p in self.control.interface['procedures']
                                                        if p['name']!='fixture_choice'])
        with self.assertRaises(Diagnostic) as caught: self.control.unit(metadata=interface)
        self.assertEqual(caught.exception.code,'S_TREE_BIND')
        self.assertEqual(parse(source),parsed)


if __name__=='__main__':
    unittest.main()
