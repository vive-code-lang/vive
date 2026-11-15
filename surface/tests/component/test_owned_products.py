"""Normal Checked construction with synthetic Core metadata, not provider authority."""
from dataclasses import FrozenInstanceError, replace
from pathlib import Path
import unittest

from surface.compiler.checking import Checked
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.model import RecordType
from surface.compiler.owned_products import check_product

PROVIDER = Path(__file__).resolve().parents[3] / 'core/std/owned_vector.vive'
SOURCE = '''module owned;
domain Meta=0..17; domain Other=0..17; domain Done=0..0;
resource Numbers using discard;
discard(take owner:Numbers)->Result[Done,Done] = vector_drop[word];
pub run(n:Meta)->Meta{return n;}
'''


def checked():
    formal = dict(name='vec', ty={'kind':'buffer', 'element':{'kind':'parameter', 'name':'T'}},
                  entry=True, ok=False, err=False, loanFrom=None)
    data = dict(nominals=[], procedures=[dict(name='vector_drop', params=['T'], keyParams=[],
                orderParams=[], formals=[formal])])
    return Checked(SOURCE, CoreLibrary.for_source(PROVIDER, data))


def product(model, **changes):
    args = dict(core_name='OwnedTrial', owner_field='data', owner_nominal='Numbers',
                metadata=[('stamp','Meta'), ('ready','Bool')]); args.update(changes)
    return check_product(model, 'Bundle', **args)


class OwnedProducts(unittest.TestCase):
    def test_descriptor_keeps_source_identity_separate_from_word_storage(self):
        model = checked(); api = model.api('run'); records = dict(model.records)
        value = product(model)
        self.assertNotIsInstance(value, RecordType)
        self.assertEqual((value.module, value.name, value.owner_nominal, value.terminal_name),
                         ('owned', 'Bundle', 'Numbers', 'discard'))
        self.assertIs(value.terminal, model.externals['discard'])
        self.assertIs(value.instance, model.core_instances['discard'])
        self.assertEqual(value.logical_fields, (('data','Numbers'), ('stamp','Meta'), ('ready','Bool')))
        self.assertEqual(value.core_fields, (('child','buffer<word>'), ('m0','word'), ('m1','word')))
        self.assertEqual([(f.kind, f.bounds) for f in value.metadata], [('Meta',(0,17)), ('Bool',(0,1))])
        self.assertEqual(value.source_singletons, (0,0))
        self.assertEqual(value.core_type, dict(kind='nominal', name='OwnedTrial', arguments=[]))
        self.assertEqual((value.private, value.owner_duties, value.copyable, value.implicit_drop), (True,1,False,False))
        self.assertEqual((model.records, model.api('run')), (records, api))
        with self.assertRaises(FrozenInstanceError): value.owner_nominal = 'Other'

    def test_equal_ranges_do_not_collapse_domain_identity_or_mutate_guards(self):
        model = checked(); value = product(model, metadata=[('a','Meta'), ('b','Other')])
        model.domains['Meta'] = (0,63)
        self.assertEqual([(f.kind, f.bounds) for f in value.metadata], [('Meta',(0,17)), ('Other',(0,17))])
        self.assertEqual(len(product(model, metadata=[]).core_fields), 1)
        self.assertEqual(len(product(model, metadata=[('m'+str(i),'Meta') for i in range(4)]).core_fields), 5)

    def test_public_non_scalar_nested_duplicate_and_bad_identity_refuse(self):
        for changes in [dict(public=True), dict(metadata=[('data','Meta')]),
                        dict(metadata=[('x','Numbers')]), dict(metadata=[('x',RecordType('R',()))]),
                        dict(metadata=[('x','Bytes')]), dict(metadata=[('m'+str(i),'Meta') for i in range(5)]),
                        dict(core_name='OwnedTrial\nresource Forged')]:
            with self.subTest(changes=changes), self.assertRaises(ValueError): product(checked(), **changes)

    def test_singletons_and_instance_port_facts_remain_exact(self):
        for kind, bad in [('singletons',(False,0)), ('singletons',(0,True)),
                          ('name','different'), ('entry',1)]:
            model = checked()
            if kind == 'singletons':
                model.externals['discard'] = replace(model.externals['discard'], constants=bad)
            else:
                model.core_instances['discard'].procedure['formals'][0][kind] = bad
            with self.subTest(kind=kind, bad=bad), self.assertRaises(ValueError): product(model)

    def test_nonordinary_or_rebound_terminal_refuses(self):
        for profile in ('pending', 'operation', 'host', 'unfinished', 'other-nominal', 'retaining', 'extra-port', 'other-target'):
            model = checked(); terminal = model.externals['discard']
            if profile == 'pending': model.pending_resources.add('Numbers')
            elif profile == 'operation': model.operation_roots.add('Numbers')
            elif profile == 'host': model.host_schemas = [{'name':'Host'}]
            elif profile == 'unfinished': model._ownership_validated = False
            else:
                changes = {'other-nominal':dict(nominal='Other'), 'retaining':dict(mode='edit'),
                           'extra-port':dict(inputs=('vec','extra')), 'other-target':dict(procedure='other')}[profile]
                model.externals['discard'] = replace(terminal, **changes)
            with self.subTest(profile=profile), self.assertRaises(ValueError): product(model)


if __name__ == '__main__': unittest.main()
