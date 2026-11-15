"""Synthetic declaration-shape controls; no Core loader, execution or provider query."""
from copy import deepcopy
from dataclasses import replace
from pathlib import Path
import re
import unittest

from surface.compiler.core_calls import CoreLibrary, OwnerCall, WordCall
from surface.compiler.core_instances import select
from surface.experiments.owned_product_core import plan_for_product, select_product

PROVIDER = Path(__file__).resolve().parents[3] / 'core/std/owned_vector.vive'


def selection():
    # Synthetic projection data tests shape validation, not checked provenance.
    formal = dict(name='vec', ty={'kind': 'buffer', 'element': {'kind': 'parameter', 'name': 'T'}},
                  entry=True, ok=False, err=False, loanFrom=None)
    interface = dict(nominals=[], procedures=[dict(name='vector_drop', params=['T'],
                     keyParams=[], orderParams=[], formals=[formal])])
    instance = select(CoreLibrary(PROVIDER, interface), 'vector_drop', ('word',))
    terminal = OwnerCall('vector_drop<word>', ('vec',), ('vec',), None, None,
                         ((True, False, False),), (0, 0), 'vec', 'Numbers', 'take')
    return terminal, instance


class OwnedProductCore(unittest.TestCase):
    def test_private_complete_plan_preserves_metadata_and_terminal_policy(self):
        terminal, instance = selection(); before = deepcopy(instance.procedure)
        plan = select_product('OwnedTrial', 2, terminal=terminal, instance=instance)
        self.assertEqual(instance.procedure, before)
        self.assertEqual(plan.field_schema, (('child', 'buffer<word>'), ('m0', 'word'), ('m1', 'word')))
        self.assertEqual(plan.typed_slots, dict(wrapper='OwnedTrial', child='buffer<word>', metadata=('word', 'word')))
        self.assertEqual(plan.source_singletons, (0, 0))
        text = plan.render(); self.assertTrue(text.startswith('private resource OwnedTrial '))
        headers = re.findall(r'^private proc (\w+) in (.*) ok (.*) err (.*)$', text, re.M)
        self.assertEqual([row[0] for row in headers], [plan.make_name, plan.unpack_name, plan.finish_name])
        self.assertEqual(headers[0][1:], ('child:buffer<word> m0:word m1:word box?:OwnedTrial', 'm0 m1 box', 'child m0 m1'))
        self.assertEqual(headers[1][1:], ('box:OwnedTrial child?:buffer<word> r0?:word r1?:word', 'child r0 r1', 'box'))
        make, unpack, finish = text.split('private proc ')[1:]
        self.assertLess(make.index('set s1 m1'), make.index('pack box child s0 s1'))
        self.assertIn('unpack box child r0 r1', unpack)
        self.assertLess(finish.index('unpack box child r0 r1'), finish.index('call vector_drop<word> child'))
        self.assertEqual(text.count('\nend\n'), 3)
        self.assertNotIn('drop box', text)
        self.assertNotIn('vector_drop<word> child 0', text)  # Singletons are not ports.

    def test_semantic_descriptor_projects_without_granting_source_construction(self):
        from surface.compiler.checking import Checked
        from surface.compiler.owned_products import check_product
        terminal, instance = selection()
        # Normal checking with synthetic metadata; not provider provenance.
        source = ("module product; domain Meta=0..17; domain Done=0..0; "
                  "resource Numbers using discard; "
                  "discard(take owner:Numbers)->Result[Done,Done]=vector_drop[word]; "
                  "pub run(n:Meta)->Meta{return n;}")
        library = CoreLibrary.for_source(PROVIDER, {
            'nominals': [], 'procedures': [{**instance.procedure,
                'params': [], 'name': 'vector_drop'}]})
        # This explicit instance takes no generic arguments in its projection.
        source = source.replace('vector_drop[word]', 'vector_drop')
        model = Checked(source, library)
        product = check_product(model, 'Bundle', core_name='OwnedTrial',
                                owner_field='data', owner_nominal='Numbers',
                                metadata=[('stamp', 'Meta'), ('ready', 'Bool')])
        plan = plan_for_product(product)
        self.assertEqual(plan.field_schema, product.core_fields)
        self.assertEqual(plan.source_singletons, product.source_singletons)
        self.assertEqual(plan.terminal_procedure, model.externals['discard'].procedure)
        self.assertEqual(product.metadata[0].bounds, (0, 17))
        self.assertNotIn('Bundle', model.resources)
        self.assertNotIn('Bundle', model.records)
        with self.assertRaises(ValueError): plan_for_product(object())

    def test_zero_and_four_metadata_words_have_no_phantom_slots(self):
        terminal, instance = selection()
        for width in (0, 4):
            with self.subTest(width=width):
                plan = select_product('OwnedTrial', width, terminal=terminal, instance=instance)
                self.assertEqual(len(plan.field_schema), width + 1)
                text = plan.render()
                self.assertEqual(text.count('\n  set '), width)
                self.assertEqual(text.count('\n  drop r'), width)
                self.assertNotRegex(text, r'\br' + str(width) + r'\b')

    def test_generated_namespace_and_width_refuse_unchecked_fragments(self):
        terminal, instance = selection()
        for name, width in [('Other', 2), ('OwnedTrial\nproc bad', 2), ('OwnedTrial', -1),
                            ('OwnedTrial', 5), ('OwnedTrial', True)]:
            with self.subTest(name=name, width=width), self.assertRaises(ValueError):
                select_product(name, width, terminal=terminal, instance=instance)

    def test_owner_plan_must_match_exact_consuming_physical_ports(self):
        terminal, instance = selection()
        bad = [replace(terminal, mode='edit'), replace(terminal, inputs=('vec', 'extra')),
               replace(terminal, formals=('extra', 'vec')), replace(terminal, success='out'),
               replace(terminal, occupancy=((True, False, True),)),
               replace(terminal, procedure='vector_drop<word>\n  drop child'),
               replace(terminal, constants=(None, 0)), replace(terminal, constants=(False, 0))]
        for item in bad:
            with self.subTest(plan=item), self.assertRaises(ValueError):
                select_product('OwnedTrial', 2, terminal=item, instance=instance)
        word = WordCall('vector_drop<word>', ('vec',), ('vec',), None, None, ((True, False, False),), (0, 0))
        with self.assertRaises(ValueError):
            select_product('OwnedTrial', 2, terminal=word, instance=instance)

    def test_borrowed_pending_host_and_extra_output_profiles_refuse(self):
        for change in ('retained', 'borrowed', 'pending', 'host', 'output', 'constraint'):
            terminal, instance = selection(); proc = instance.procedure
            if change == 'retained': proc['formals'][0]['ok'] = True
            elif change == 'borrowed': proc['formals'][0]['loanFrom'] = 'root'
            elif change in ('pending', 'host'):
                proc['formals'][0]['ty'] = dict(kind='nominal', name='Other', arguments=[])
                instance.library.interface['nominals'] = [dict(name='Other', params=[], constructible=False,
                    hostOwned=change == 'host', anchor={'kind': 'word'} if change == 'pending' else None)]
            elif change == 'output': proc['formals'].append(dict(name='out', ty={'kind': 'word'}, entry=False, ok=True, err=False))
            else: proc['keyParams'] = ['T']
            with self.subTest(profile=change), self.assertRaises(ValueError):
                select_product('OwnedTrial', 2, terminal=terminal, instance=instance)


if __name__ == '__main__':
    unittest.main()
