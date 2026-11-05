"""Host references have distinct syntax without granting Source host admission."""
from dataclasses import FrozenInstanceError
from pathlib import Path
import tempfile
import unittest

from surface.compiler.checking import Checked
from surface.compiler.model import Diagnostic, HostType, Token, Type, unify
from surface.compiler.modules import load
from surface.compiler.parser import Parser, RESERVED


class HostTypeSyntax(unittest.TestCase):
    def test_immutable_host_identity_does_not_equal_an_ordinary_name(self):
        kind = HostType('Order')
        self.assertEqual(kind, HostType('Order'))
        self.assertNotEqual(kind, HostType('Index'))
        self.assertNotEqual(kind, 'Order')
        self.assertNotIsInstance(kind, str)
        self.assertEqual(len({kind, 'Order', HostType('Order')}), 2)
        self.assertEqual(kind.api(), {'host': 'Order'})
        self.assertEqual(str(kind), 'host Order')
        with self.assertRaises(FrozenInstanceError):
            kind.name = 'Index'
        with self.assertRaises(Diagnostic) as caught:
            unify(Type(kind), Type('Order'), Token('value', 1, 1))
        self.assertEqual(caught.exception.code, 'S_TYPE')

    def test_two_explicit_view_parameters_remain_host_nodes(self):
        source = '''module syntax;
pub run(view order:host Order, view index:host Index)->Bool {
  return true;
}
'''
        _, _, functions = Parser(source).parse()
        fn = functions['run']
        self.assertEqual(fn.annotations, {'order': HostType('Order'), 'index': HostType('Index')})
        self.assertEqual(fn.modes, {'order': 'view', 'index': 'view'})
        self.assertEqual(fn.result, 'Bool')
        self.assertEqual([kind.text for _, kind in fn.params], ['host', 'host'])

    def test_monomorphic_qualified_reference_is_syntax_not_a_schema_lookup(self):
        source = 'module syntax; pub run(view input:host schema.Order)->Bool { return true; }'
        _, _, functions = Parser(source, allow_imports=True).parse()
        self.assertEqual(functions['run'].annotations['input'], HostType('schema.Order'))
        for spelling in ('host Order[Bool]', 'host Order<Bool>'):
            with self.subTest(spelling=spelling), self.assertRaises(Diagnostic) as caught:
                Parser(f'module syntax; pub run(view input:{spelling})->Bool {{ return true; }}').parse()
            self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')

    def test_host_reference_nodes_can_be_rejected_later_in_every_type_position(self):
        source = '''module syntax;
sum Held { Empty, Borrowed(host Order) }
forward(order:host Order)->host Order { return order; }
'''
        parser = Parser(source)
        _, _, functions = parser.parse()
        self.assertEqual(parser.sums['Held'].payloads('Borrowed'), (HostType('Order'),))
        self.assertEqual(functions['forward'].result, HostType('Order'))
        self.assertEqual(functions['forward'].modes, {})

    def test_host_does_not_introduce_a_field_declaration_grammar(self):
        with self.assertRaises(Diagnostic) as caught:
            Parser('module syntax; host Order conditions:Bool; pub run()->Bool { return true; }').parse()
        self.assertEqual(caught.exception.code, 'S_SYNTAX')

    def test_existing_scalar_domain_and_function_named_host_still_check(self):
        self.assertNotIn('host', RESERVED)
        for source, domain in [
            ('module domain_name; pub domain host=0..9; pub run(value:host)->host { return value; }', 'host'),
            ('module function_name; pub domain N=0..9; host(value:N)->N { return value; } '
             'pub run(value:N)->N { return host(value); }', 'N'),
        ]:
            with self.subTest(domain=domain):
                checked = Checked(source)
                self.assertEqual(checked.api('run')['functions']['run']['parameters'], [['value', domain]])
                self.assertEqual(checked.api('run')['profile'], 'scalar-0')

    def test_host_annotation_cannot_fall_back_to_a_scalar_domain_named_host(self):
        for access in ('', 'view '):
            source = ('module no_host_admission;\n'
                      'pub domain host=0..9;\n'
                      f'pub run({access}value:host Order)->host {{ return value; }}\n')
            with self.subTest(access=access), self.assertRaises(Diagnostic) as caught:
                Checked(source)
            self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')

    def test_qualified_host_Reply_keeps_its_Source_import_identity(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root/'lib').mkdir()
            (root/'lib/types.vive').write_text('''module lib.types;
pub domain N=0..9;
pub sum Reply { Err(N), Ok(N) }
pub choose(value:N)->Reply { return Ok(value); }
''')
            source = root/'source.vive'
            source.write_text('''module client;
import lib.types as host;
pub run(value:host.N)->host.Reply { return host.choose(value); }
''')
            parsed = Parser(source.read_text(), allow_imports=True)
            _, _, functions = parsed.parse()
            self.assertEqual(functions['run'].result, 'host.Reply')
            self.assertEqual(functions['run'].annotations['value'], 'host.N')
            checked = load(source)
            self.assertEqual(checked.api('run')['functions']['run']['result'], 'lib.types.Reply')
            self.assertEqual(checked.api('run')['profile'], 'scalar-0')

    def test_imported_host_nodes_have_an_explicit_unsupported_boundary(self):
        # This temporary guard prevents a Python membership TypeError until the
        # separately reviewed checked-host admission layer replaces it.
        forms = [
            'pub run(view input:host Order)->Bool { return true; }',
            'pub run()->host Order { return true; }',
            'sum Held { Empty, Borrowed(host Order) } pub run()->Bool { return true; }',
        ]
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root/'lib').mkdir()
            (root/'lib/types.vive').write_text('module lib.types; pub domain N=0..9;')
            for form in forms:
                with self.subTest(form=form):
                    source = root/'source.vive'
                    source.write_text('module client; import lib.types as types;\n'+form)
                    with self.assertRaises(Diagnostic) as caught:
                        load(source)
                    self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')


if __name__ == '__main__':
    unittest.main()
