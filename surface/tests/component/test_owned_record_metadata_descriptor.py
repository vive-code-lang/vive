"""Read declared nested metadata layouts from the native ownership model."""
import unittest

from surface.tests.fixtures.owned_product import SOURCE, checked, declared
from surface.tests.native import Diagnostic

NESTED = '''
domain Count=2..9; domain Wide=0..63;
record Pair { z:Count; a:Bool; }
record MetaRecord { pair:Pair; tail:Wide; }
record Bundle { data:Numbers; snapshot:MetaRecord; last:Count; }
'''


class OwnedRecordMetadataDescriptor(unittest.TestCase):
    def test_declaration_order_and_flat_metadata_leaves(self):
        value = declared(checked(SOURCE + NESTED))
        self.assertEqual(value['logicalFields'], [['data','Numbers'], ['snapshot','MetaRecord'], ['last','Count']])
        self.assertEqual([(f['kind'], f['bounds'], f['width'], f['leafTypes']) for f in value['metadata']],
                         [('MetaRecord',None,3,['Count','Bool','Wide']), ('Count',[2,9],1,['Count'])])
        self.assertEqual(value['metadataWords'], 4)
        self.assertEqual(value['coreFields'], [['child','buffer<word>'], ['m0','word'], ['m1','word'],
                                               ['m2','word'], ['m3','word']])

    def test_signed_metadata_follows_standalone_ownership_profile(self):
        with self.assertRaises(Diagnostic) as caught:
            checked(SOURCE + NESTED.replace('domain Count=2..9;', 'domain Count=-9..9;'))
        self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')

    def test_scalar_metadata_and_zero_metadata(self):
        value = declared(checked(SOURCE + 'record Bundle { data:Numbers; stamp:Meta; ready:Bool; }'))
        self.assertEqual([(f['bounds'], f['width'], f['leafTypes']) for f in value['metadata']],
                         [([0,17],1,['Meta']), ([0,1],1,['Bool'])])
        self.assertEqual(declared(checked(SOURCE + 'record Bundle { data:Numbers; }'))['metadataWords'], 0)

    def test_nesting_an_owner_or_exceeding_four_flattened_leaves_refuses(self):
        for change in [NESTED + 'record Outer { inner:Bundle; }',
                       NESTED.replace('last:Count;', 'last:Pair;')]:
            with self.subTest(change=change), self.assertRaises(Diagnostic) as caught:
                checked(SOURCE + change)
            self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')


if __name__ == '__main__':
    unittest.main()
