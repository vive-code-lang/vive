"""Project an internal product from the ordinary checked resource binding."""
import unittest

from surface.tests.fixtures.owned_product import FIELDS, SOURCE, checked, product
from surface.tests.native import Diagnostic


class OwnedProducts(unittest.TestCase):
    def test_descriptor_retains_source_identity_and_physical_word_storage(self):
        model = checked()
        value = product(model)
        self.assertEqual([value[field] for field in ('module', 'name', 'ownerNominal', 'terminalName')],
                         ['owned', 'Bundle', 'Numbers', 'discard'])
        self.assertEqual(value['logicalFields'], [list(row) for row in FIELDS])
        self.assertEqual(value['coreFields'], [['child','buffer<word>'], ['m0','word'], ['m1','word']])
        self.assertEqual([(f['kind'], f['bounds']) for f in value['metadata']],
                         [('Meta', [0, 17]), ('Bool', [0, 1])])
        self.assertEqual(value['sourceSingletons'], [0, 0])
        self.assertNotIn('Bundle', model.observation['resources'])
        self.assertNotIn('Bundle', model.observation['records'])
        self.assertNotIn('Bundle', model.api('run').get('records', {}))

    def test_equal_ranges_keep_distinct_nominal_domains(self):
        value = product(checked(), [FIELDS[0], ('a', 'Meta'), ('b', 'Other')])
        self.assertEqual([(f['kind'], f['bounds']) for f in value['metadata']],
                         [('Meta', [0, 17]), ('Other', [0, 17])])

    def test_singletons_come_from_checked_source_domains(self):
        model = checked(SOURCE.replace('domain Done=0..0;', 'domain Done=3..3; domain ErrCode=9..9;')
                        .replace('Result[Done,Done]', 'Result[Done,ErrCode]'))
        value = product(model)
        self.assertEqual(value['sourceSingletons'], [3,9])
        self.assertIn('call vector_drop<word> child -> done refused', value['core'])

    def test_existing_name_metadata_collisions_and_invalid_fields_refuse(self):
        cases = [
            ('Meta', FIELDS, 'collides'),
            ('Bundle', [('data', 'Numbers'), ('data', 'Meta')], 'duplicate'),
            ('Bundle', [FIELDS[0], ('next', 'Numbers')], 'copyable records or scalar'),
            ('Bundle', [FIELDS[0], ('extra', 'Bytes')], 'local declared contract'),
            ('Bundle', [FIELDS[0], ('other', 'Unknown')], 'local declared contract'),
            ('Bundle', [('data', 'Meta')], 'ordinary resource'),
        ]
        for record, fields, message in cases:
            with self.subTest(name=record, fields=fields), self.assertRaisesRegex(RuntimeError, message):
                product(checked(), fields, record=record)

    def test_pending_owner_and_nonconsuming_terminal_refuse(self):
        with self.assertRaises(Diagnostic) as pending:
            product(checked(SOURCE.replace('resource Numbers using discard;', 'resource Numbers;')))
        self.assertEqual(pending.exception.code, 'S_OPERATION')
        with self.assertRaises(Diagnostic) as retaining:
            product(checked(SOURCE.replace('take owner:', 'edit owner:')))
        self.assertEqual(retaining.exception.code, 'S_RESOURCE')


if __name__ == '__main__':
    unittest.main()
