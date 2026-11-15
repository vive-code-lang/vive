"""Normal Checked/synthetic Core projection controls; no execution authority."""
import unittest
from pathlib import Path
import tempfile

from surface.compiler.modules import load

from surface.compiler.model import Diagnostic, HostType, RecordType, ResultType, Token
from surface.compiler.owned_products import check_product
from surface.compiler.owned_records import describe, separate
from surface.tests.component.test_owned_products import SOURCE, checked

TOKEN = Token('Bundle', 7, 3)
FIELDS = (('data','Numbers'), ('stamp','Meta'), ('ready','Bool'))


def split(model, records, public=()):
    return separate(model, records, {'Bundle':TOKEN}, TOKEN, set(public))


class OwnedRecords(unittest.TestCase):
    def test_separate_before_scalar_flattening_does_not_mutate_records(self):
        model = checked(); value = RecordType('Pair', (('x','Meta'),))
        records = {'Pair':value, 'Bundle':RecordType('Bundle', FIELDS)}
        scalar, schemas = split(model, records)
        self.assertIs(scalar['Pair'], value)
        self.assertEqual(schemas, {'Bundle':FIELDS})
        self.assertEqual(set(records), {'Pair','Bundle'})
        self.assertEqual(model.records, {})
        self.assertNotIn('Bundle', model.resources)

    def test_typed_description_precedes_custody_without_forging_it(self):
        model = checked(); model._ownership_validated = False
        _, schemas = split(model, {'Bundle':RecordType('Bundle', FIELDS)})
        value = describe(model, schemas)['Bundle']
        self.assertEqual((value.core_name, value.logical_fields), ('OwnedSurface0', FIELDS))
        self.assertIs(value.terminal, model.externals['discard'])
        self.assertEqual(value.source_singletons, (0,0))
        self.assertFalse(model._ownership_validated)
        with self.assertRaisesRegex(ValueError, 'completed ordinary'):
            check_product(model, 'Bundle', core_name='OwnedTrial', owner_field='data', owner_nominal='Numbers')

    def test_normal_linked_module_keeps_canonical_owner_and_domain_identity(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'source.vive'; path.write_text(SOURCE.replace('domain Meta=', 'pub domain Meta=', 1) + 'pub record Visible { ready:Bool; }')
            model = load(path, checked().library)
        fields = (('data','owned.Numbers'), ('stamp','owned.Meta'), ('ready','Bool'))
        scalar, schemas = split(model, {'owned.Bundle':RecordType('owned.Bundle', fields)})
        self.assertEqual(scalar, {})
        value = describe(model, schemas)['owned.Bundle']
        self.assertEqual((value.module, value.name, value.logical_fields), ('owned','Bundle',fields))
        self.assertEqual(value.terminal_name, model.resources['owned.Numbers'].text)
        self.assertIs(value.terminal, model.externals[value.terminal_name])

    def test_generated_names_are_deterministic_and_check_worker_collisions(self):
        model = checked(); model.functions['OwnedSurface0_make'] = object()
        model.library.interface['nominals'].append({'name':'OwnedSurface1'})
        schemas = {'Zed':FIELDS, 'Alpha':FIELDS}
        plans = describe(model, schemas)
        self.assertEqual([plans[n].core_name for n in ['Alpha','Zed']], ['OwnedSurface2','OwnedSurface3'])
        self.assertEqual({n:p.core_name for n,p in describe(model, dict(reversed(list(schemas.items())))).items()},
                         {n:p.core_name for n,p in plans.items()})

    def test_public_and_invalid_shapes_keep_source_diagnostics(self):
        bad = [(('x','Meta'), ('data','Numbers')), FIELDS + (('other','Numbers'),),
               (('data','Numbers'), ('x',HostType('Host'))),
               (('data','Numbers'), ('x',ResultType('Meta','Done'))),
               (('data','Numbers'), ('x','Pair')),
               (('data','Numbers'), *tuple(('m'+str(i),'Meta') for i in range(5)))]
        for fields in bad:
            with self.subTest(fields=fields), self.assertRaises(Diagnostic) as caught:
                split(checked(), {'Bundle':RecordType('Bundle', fields)})
            self.assertEqual((caught.exception.code, caught.exception.token), ('S_UNSUPPORTED',TOKEN))
        with self.assertRaises(Diagnostic) as caught:
            split(checked(), {'Bundle':RecordType('Bundle', FIELDS)}, ('Bundle',))
        self.assertEqual(caught.exception.code, 'S_VISIBILITY')

    def test_nested_qualified_and_pending_profiles_refuse(self):
        for kind in ('nested', 'qualified', 'pending'):
            model = checked(); records = {'Bundle':RecordType('Bundle', FIELDS)}
            if kind == 'nested': records['Outer'] = RecordType('Outer', (('inner','Bundle'),))
            elif kind == 'qualified': records = {'mod.Bundle':RecordType('mod.Bundle', FIELDS)}
            else: model.pending_resources.add('Numbers')
            with self.subTest(kind=kind), self.assertRaises(Diagnostic) as caught: split(model, records)
            self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')


if __name__ == '__main__': unittest.main()
