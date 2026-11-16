"""Classify real Source records and observe their checked provider bindings."""
import tempfile
import unittest
from pathlib import Path

from surface.tests.fixtures.owned_product import PROVIDER, SOURCE, checked, declared, interface
from surface.tests.native import Diagnostic, Provider, load


class OwnedRecords(unittest.TestCase):
    def test_ordinary_record_and_private_owner_declarations_keep_distinct_layouts(self):
        program = checked(SOURCE + 'record Pair { x:Meta; } record Bundle { data:Numbers; pair:Pair; }')
        value = declared(program)
        self.assertEqual(program.observation['records']['Pair'], [['x', 'Meta']])
        self.assertEqual(value['logicalFields'], [['data','Numbers'], ['pair','Pair']])
        self.assertEqual(value['terminalName'], 'discard')
        self.assertNotIn('Bundle', program.observation['resources'])

    def test_linked_module_uses_its_own_owner_and_domain_declarations(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'owned.vive').write_text(SOURCE.replace('domain Meta=', 'pub domain Meta=') + 'record Bundle { data:Numbers; stamp:Meta; ready:Bool; }')
            entry = root / 'main.vive'
            entry.write_text('module root; import owned as o; pub run(flag:Bool)->Bool{return flag;}')
            model = load(entry, Provider.for_source(PROVIDER, interface()))
            value = declared(model, 'owned.Bundle')
        self.assertEqual(value['module'], 'owned')
        self.assertEqual(value['logicalFields'], [['data','owned.Numbers'], ['stamp','owned.Meta'], ['ready','Bool']])
        self.assertEqual(value['terminalName'].split('.')[-1], 'discard')

    def test_nominal_names_distinguish_two_private_products_independent_of_order(self):
        a = 'record Alpha { data:Numbers; ready:Bool; }'
        z = 'record Zed { data:Numbers; stamp:Meta; }'
        first, second = checked(SOURCE + a + z), checked(SOURCE + z + a)
        names = [declared(first, key)['coreName'] for key in ('Alpha','Zed')]
        self.assertEqual(len(set(names)), 2)
        self.assertEqual(names, [declared(second, key)['coreName'] for key in ('Alpha','Zed')])

    def test_declared_record_requires_sole_checked_buffer_terminal(self):
        source = SOURCE + 'record Bundle { data:Numbers; stamp:Meta; }'
        opaque = interface()
        opaque['procedures'][0]['formals'][0]['ty'] = dict(kind='nominal', name='OtherOwner', arguments=[])
        opaque['nominals'] = [dict(name='OtherOwner', params=[], resource=True, hostOwned=False,
                                  constructible=False, fields=[])]
        extra = interface()
        extra['procedures'][0]['formals'].append(dict(name='out', ty={'kind':'word'},
                                                     entry=False, ok=True, err=False))
        for projection in (opaque, extra):
            with self.subTest(projection=projection), self.assertRaises(Diagnostic) as caught:
                checked(source, projection)
            self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')
            self.assertEqual(caught.exception.token.line, 6)

    def test_public_and_invalid_owned_shapes_keep_source_diagnostics(self):
        for declaration, code in [
                ('pub record Bundle { data:Numbers; }', 'S_VISIBILITY'),
                ('record Bundle { x:Meta; data:Numbers; }', 'S_UNSUPPORTED'),
                ('record Bundle { data:Numbers; second:Numbers; }', 'S_UNSUPPORTED'),
                ('record Bundle { data:Numbers; extra:Result[Meta,Done]; }', 'S_UNSUPPORTED'),
                ('record Bundle { data:Numbers; a:Meta; b:Meta; c:Meta; d:Meta; e:Meta; }', 'S_UNSUPPORTED')]:
            with self.subTest(declaration=declaration), self.assertRaises(Diagnostic) as caught:
                checked(SOURCE + declaration)
            self.assertEqual(caught.exception.code, code)


if __name__ == '__main__':
    unittest.main()
