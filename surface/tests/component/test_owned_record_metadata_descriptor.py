"""Synthetic descriptor/layout checks, not provider or Source execution evidence."""
from types import SimpleNamespace
import unittest

from surface.compiler.model import Diagnostic, RecordType, Token
from surface.compiler.owned_product_core import plan_for_product, select_product
from surface.compiler.owned_products import MetadataField, check_product
from surface.compiler.owned_records import describe, separate
from surface.tests.component.test_owned_product_core import selection


def model():
    terminal, instance = selection()
    return SimpleNamespace(module='sample', _ownership_validated=True,
        domains={'Signed': (-9, 9), 'Wide': (0, 63)}, records={}, sums={}, functions={},
        resources={'Numbers': Token('discard', 1, 1)}, pending_resources=set(),
        operation_roots=set(), host_schemas=[], externals={'discard': terminal},
        core_instances={'discard': instance}, resource_core_types={'Numbers':
            {'kind': 'buffer', 'element': {'kind': 'word'}}},
        resource_core_names={'Numbers': 'buffer<word>'}, library=None)


def product(checked, metadata):
    return check_product(checked, 'Bundle', core_name='OwnedTrial', owner_field='data',
                         owner_nominal='Numbers', metadata=metadata)


class OwnedRecordMetadataDescriptor(unittest.TestCase):
    def test_nested_logical_metadata_uses_declaration_order_and_four_physical_words(self):
        checked = model()
        checked.records = {
            'Pair': RecordType('Pair', (('z', 'Signed'), ('a', 'Bool')), ('Signed', 'Bool')),
            'Meta': RecordType('Meta', (('pair', 'Pair'), ('tail', 'Wide')),
                               ('Signed', 'Bool', 'Wide'))}
        value = product(checked, [('snapshot', 'Meta'), ('last', 'Signed')])
        self.assertEqual(value.logical_fields,
                         (('data', 'Numbers'), ('snapshot', 'Meta'), ('last', 'Signed')))
        self.assertEqual([(f.kind, f.bounds, f.width, f.leaf_types) for f in value.metadata],
                         [('Meta', None, 3, ('Signed', 'Bool', 'Wide')),
                          ('Signed', (-9, 9), 1, ('Signed',))])
        self.assertEqual(value.metadata_words, 4)
        self.assertEqual(value.core_fields, (('child', 'buffer<word>'),
                         ('m0', 'word'), ('m1', 'word'), ('m2', 'word'), ('m3', 'word')))
        plan = plan_for_product(value)
        self.assertEqual(plan.metadata_words, 4)
        self.assertEqual(plan.render(), select_product('OwnedTrial', 4,
                         terminal=value.terminal, instance=value.instance).render())

    def test_scalar_bounds_and_worker_bytes_remain_compatible(self):
        checked = model(); value = product(checked, [('stamp', 'Signed'), ('ready', 'Bool')])
        self.assertEqual([(f.bounds, f.width, f.leaf_types) for f in value.metadata],
                         [((-9, 9), 1, ('Signed',)), ((0, 1), 1, ('Bool',))])
        self.assertEqual(MetadataField('old', 'Wide', (0, 63)).width, 1)
        self.assertEqual(plan_for_product(value).render(), select_product('OwnedTrial', 2,
                         terminal=value.terminal, instance=value.instance).render())
        self.assertEqual(product(checked, []).metadata_words, 0)

    def test_preliminary_separation_defers_layout_but_never_nests_an_owner(self):
        checked = model(); token = Token('Bundle', 1, 1)
        pair = RecordType('Pair', (('z', 'Signed'), ('a', 'Bool')))
        fields = (('data', 'Numbers'), ('meta', 'Pair'))
        records = {'Pair': pair, 'Bundle': RecordType('Bundle', fields)}
        scalar, schemas = separate(checked, records, {}, token, set())
        self.assertIs(scalar['Pair'], pair)
        self.assertEqual(schemas, {'Bundle': fields})
        checked.records = {'Pair': RecordType('Pair', pair.fields, ('Signed', 'Bool'))}
        self.assertEqual(describe(checked, schemas)['Bundle'].metadata_words, 2)
        records['Outer'] = RecordType('Outer', (('nested', 'Bundle'),))
        with self.assertRaises(Diagnostic): separate(checked, records, {}, token, set())

    def test_flattened_overflow_unprepared_and_imported_metadata_refuse(self):
        for name, record, fields in [
            ('Huge', RecordType('Huge', (), ('Wide',) * 5), [('x', 'Huge')]),
            ('Pair', RecordType('Pair', (('x', 'Wide'),)), [('x', 'Pair')]),
            ('Empty', RecordType('Empty', ()), [('x', 'Empty')]),
            ('other.Pair', RecordType('other.Pair', (), ('Wide',)), [('x', 'other.Pair')]),
            ('Pair', RecordType('Pair', (), ('other.Wide',)), [('x', 'Pair')]),
            ('Pair', RecordType('Pair', (), ('Wide', 'Bool', 'Signed')),
             [('x', 'Pair'), ('y', 'Wide'), ('z', 'Bool')])]:
            checked = model(); checked.domains['other.Wide'] = (0, 63); checked.records[name] = record
            with self.subTest(name=name, fields=fields), self.assertRaises(ValueError):
                product(checked, fields)


if __name__ == '__main__': unittest.main()
