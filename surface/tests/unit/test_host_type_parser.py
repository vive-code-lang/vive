"""Host references have distinct syntax without granting Source host admission."""
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, check, declarations, load, parse


class HostTypeSyntax(unittest.TestCase):
    def test_host_and_ordinary_references_with_the_same_name_are_distinct(self):
        source = ('module identity; domain Order=0..9; '
                  'pub run(view h:host Order, scalar:Order)->Order { return scalar; }')
        parameters = declarations(source)['run']['params']
        self.assertEqual([(p['type']['kind'], p['type']['name']['text']) for p in parameters],
                         [('host', 'Order'), ('named', 'Order')])

    def test_two_explicit_view_parameters_remain_host_nodes(self):
        source = '''module syntax;
pub run(view order:host Order, view index:host Index)->Bool {
  return true;
}
'''
        fn = declarations(source)['run']
        self.assertEqual([(p['name']['text'], p['mode'], p['type']['kind'], p['type']['name']['text'])
                          for p in fn['params']],
                         [('order', 'view', 'host', 'Order'), ('index', 'view', 'host', 'Index')])
        self.assertEqual(fn['result']['name']['text'], 'Bool')

    def test_monomorphic_qualified_reference_is_syntax_not_a_schema_lookup(self):
        source = 'module syntax; pub run(view input:host schema.Order)->Bool { return true; }'
        ty = declarations(source)['run']['params'][0]['type']
        self.assertEqual((ty['kind'], ty['name']['text']), ('host', 'schema.Order'))
        for spelling in ('host Order[Bool]', 'host Order<Bool>'):
            with self.subTest(spelling=spelling), self.assertRaises(Diagnostic) as caught:
                parse(f'module syntax; pub run(view input:{spelling})->Bool {{ return true; }}')
            self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')

    def test_host_reference_nodes_can_be_rejected_later_in_every_type_position(self):
        source = '''module syntax;
sum Held { Empty, Borrowed(host Order) }
forward(order:host Order)->host Order { return order; }
'''
        decls = declarations(source)
        variant = next(v for v in decls['Held']['variants'] if v['tag']['text'] == 'Borrowed')
        kind, = variant['payload']
        self.assertEqual((kind['kind'], kind['name']['text']), ('host', 'Order'))
        result = decls['forward']['result']
        self.assertEqual((result['kind'], result['name']['text']), ('host', 'Order'))
        self.assertEqual(decls['forward']['params'][0]['mode'], 'value')

    def test_host_does_not_introduce_a_field_declaration_grammar(self):
        with self.assertRaises(Diagnostic) as caught:
            parse('module syntax; host Order conditions:Bool; pub run()->Bool { return true; }')
        self.assertEqual(caught.exception.code, 'S_SYNTAX')

    def test_existing_scalar_domain_and_function_named_host_still_check(self):
        for source, domain in [
            ('module domain_name; pub domain host=0..9; pub run(value:host)->host { return value; }', 'host'),
            ('module function_name; pub domain N=0..9; host(value:N)->N { return value; } '
             'pub run(value:N)->N { return host(value); }', 'N'),
        ]:
            with self.subTest(domain=domain):
                checked = check(source)
                self.assertEqual(checked.api('run')['functions']['run']['parameters'], [['value', domain]])
                self.assertEqual(checked.api('run')['profile'], 'scalar-0')

    def test_host_annotation_cannot_fall_back_to_a_scalar_domain_named_host(self):
        for access in ('', 'view '):
            source = ('module no_host_admission;\n'
                      'pub domain host=0..9;\n'
                      f'pub run({access}value:host Order)->host {{ return value; }}\n')
            with self.subTest(access=access), self.assertRaises(Diagnostic) as caught:
                check(source)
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
            fn = declarations(source.read_text())['run']
            self.assertEqual(fn['result']['name']['text'], 'host.Reply')
            self.assertEqual(fn['params'][0]['type']['name']['text'], 'host.N')
            checked = load(source)
            self.assertEqual(checked.api('run')['functions']['run']['result'], 'lib.types.Reply')
            self.assertEqual(checked.api('run')['profile'], 'scalar-0')

    def test_imported_host_nodes_require_provider_and_forbid_stored_types(self):
        forms = [
            ('pub run(view input:host Order)->Bool { return true; }', 'S_LIBRARY'),
            ('pub run()->host Order { return true; }', 'S_UNSUPPORTED'),
            ('sum Held { Empty, Borrowed(host Order) } pub run()->Bool { return true; }', 'S_UNSUPPORTED'),
        ]
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root/'lib').mkdir()
            (root/'lib/types.vive').write_text('module lib.types; pub domain N=0..9;')
            for form, code in forms:
                with self.subTest(form=form):
                    source = root/'source.vive'
                    source.write_text('module client; import lib.types as types;\n'+form)
                    with self.assertRaises(Diagnostic) as caught:
                        load(source)
                    self.assertEqual(caught.exception.code, code)


if __name__ == '__main__':
    unittest.main()
