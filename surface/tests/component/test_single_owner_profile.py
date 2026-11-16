"""One-owner checks on complete Surface programs and supplied provider declarations."""
import unittest

from surface.tests.native import Diagnostic, Provider, check
from surface.tests.component.test_nested_owners import HERE, interface


PREFIX = '''module single_owner;
domain Value=0..63;
domain Code=0..63;
resource Lease using finish;
open_outer()->Result[Lease,Code];
open_inner()->Result[Lease,Code];
finish(take owner:Lease)->Result[Value,Code];
'''
NESTED = '''pub run()->Result[Value,Code] {
  match open_outer() {
    Err(e)=>{return Err(e);}
    Ok(outer)=>{
      match open_inner() {
        Err(e)=>{done:=finish(outer);return Err(e);}
        Ok(inner)=>{a:=finish(inner);b:=finish(outer);return Ok(7);}
      }
    }
  }
}
'''
SEQUENTIAL = '''pub run()->Result[Value,Code] {
  match open_outer() {
    Err(e)=>{return Err(e);}
    Ok(outer)=>{
      done:=finish(outer);
      match open_inner() {
        Err(e)=>{return Err(e);}
        Ok(inner)=>{done:=finish(inner);return Ok(7);}
      }
    }
  }
}
'''


def variant_program(full=1, empty=0, *, stored=False, retained=False):
    """Bind a success-only Core variant and settle the owners in its selected arm."""
    schema = interface()
    owner = {'kind': 'nominal', 'name': 'Lease', 'arguments': []}
    choice = {'kind': 'nominal', 'name': 'OpaqueChoice', 'arguments': []}
    alternatives = [('Full', full), ('Empty', empty)]
    schema['nominals'].append(dict(
        name='OpaqueChoice', params=[], fields=[], resource=False, hostOwned=False,
        constructible=False, alternatives=[dict(name=name, payload=[owner] * width)
                                          for name, width in alternatives]))
    schema['procedures'].append(dict(name='make', params=[], keyParams=[], orderParams=[],
        formals=[dict(name='out', ty=choice, loanFrom=None, entry=False, ok=True, err=False)]))
    def constructor(name, fields):
        return name + ('(' + ','.join(fields) + ')' if fields else '')
    arms = []
    declarations = []
    for tag, width in alternatives:
        names = ['payload' + str(i) for i in range(width)]
        declarations.append(constructor(tag, ['Lease'] * width))
        settle = ''.join(f'done{i}:=finish({n});' for i, n in enumerate(reversed(names)))
        arms.append(constructor(tag, names) + '=>{' + settle + 'return 0;}')
    prefix = 'sum Choice {' + ','.join(declarations) + '}\nmake()->Choice;\n'
    expression = 'saved' if stored else 'make()'
    leaf = ('leaf(' + ('edit held:Lease' if retained else '') + ')->Value{' +
            ('saved:=make();' if stored else '') + 'match ' + expression + '{' + ''.join(arms) + '}}')
    caller = ('' if retained else 'relay()->Value{return leaf();} run(edit held:Lease)->Value{return relay();}')
    return prefix + leaf + caller + 'pub entry()->Value{return 0;}', schema


class SingleOwnerProfile(unittest.TestCase):
    def checked(self, body, schema=None, **options):
        return check(PREFIX + body, Provider(HERE / 'library.vive', schema or interface()), **options)

    def assert_site(self, body, error, token):
        line = (PREFIX + body).splitlines()[error.token.line - 1]
        self.assertTrue(line[error.token.column - 1:].startswith(token), error.record())

    def test_selection_restricts_only_named_functions(self):
        self.checked(NESTED)
        self.checked(NESTED + 'idle()->Value{return 0;}', single_owner_functions=['idle'])
        with self.assertRaises(Diagnostic) as caught:
            self.checked(NESTED, single_owner_functions=['run'])
        self.assertEqual(caught.exception.code, 'S_SCOPE')
        self.assert_site(NESTED, caught.exception, 'open_inner')

    def test_one_simultaneous_owner_is_not_a_total_acquisition_limit(self):
        self.checked(SEQUENTIAL, single_owner_functions=['run'])

    def test_later_ordinary_owner_loss_wins_over_collected_profile_error(self):
        source = NESTED.replace('a:=finish(inner);b:=finish(outer);', 'a:=finish(inner);')
        with self.assertRaises(Diagnostic) as caught:
            self.checked(source, single_owner_functions=['run'])
        self.assertEqual(caught.exception.code, 'S_RESOURCE')
        self.assertIn('return', caught.exception.message)
        # Whole-graph validation is mandatory, including an unused later body.
        source = NESTED + '''unused(edit owner:Lease)->Result[Value,Code] {
          match open_inner(){Err(e)=>{return Err(e);}Ok(inner)=>{return Ok(0);}}
        }'''
        with self.assertRaises(Diagnostic) as caught:
            self.checked(source, single_owner_functions=['run'])
        self.assertEqual(caught.exception.code, 'S_RESOURCE')

    def test_type_error_wins_before_any_ownership_selection(self):
        source = NESTED.replace('return Ok(7);', 'return Ok(absent);')
        with self.assertRaises(Diagnostic) as caught:
            self.checked(source, single_owner_functions=['run'])
        self.assertEqual(caught.exception.code, 'S_NAME')

    def test_acquiring_scalar_helper_keeps_original_resource_cause(self):
        helper = '''acquire_scalar()->Result[Value,Code]{
          match open_inner(){Err(e)=>{return Err(e);}Ok(h)=>{done:=finish(h);return Ok(0);}}
        }
        relay()->Result[Value,Code]{return acquire_scalar();}
        '''
        source = SEQUENTIAL.replace('done:=finish(outer);', 'work:=relay();done:=finish(outer);')
        with self.assertRaises(Diagnostic) as caught:
            self.checked(helper + source, single_owner_functions=['run'])
        self.assertEqual(caught.exception.code, 'S_RESOURCE')
        self.assert_site(helper + source, caught.exception, 'relay')
        self.assertIn('acquiring another owner', caught.exception.message)
        # The same helper is legal once the caller's exact owner is consumed.
        after = SEQUENTIAL.replace('done:=finish(outer);', 'done:=finish(outer);work:=relay();')
        self.checked(helper + after, single_owner_functions=['run'])

    def test_transitive_production_is_detected_at_the_call_in_the_selected_body(self):
        for stored in (False, True):
            body, schema = variant_program(stored=stored)
            with self.subTest(stored=stored):
                self.checked(body, schema)
                with self.assertRaises(Diagnostic) as caught:
                    self.checked(body, schema, single_owner_functions=['run'])
                self.assertEqual(caught.exception.code, 'S_SCOPE')
                self.assert_site(body, caught.exception, 'relay')
                self.checked(body.replace('return relay();', 'return 0;'), schema,
                             single_owner_functions=['run'])

    def test_selected_variant_arm_counts_simultaneous_owners(self):
        for stored in (False, True):
            with self.subTest(stored=stored):
                body, schema = variant_program(full=2, stored=stored)
                self.checked(body, schema)
                with self.assertRaises(Diagnostic) as caught:
                    self.checked(body, schema, single_owner_functions=['leaf'])
                self.assertEqual(caught.exception.code, 'S_SCOPE')
                body, schema = variant_program(full=1, empty=1, stored=stored)
                self.checked(body, schema, single_owner_functions=['leaf'])

    def test_a_variant_producer_cannot_add_to_a_retained_parameter(self):
        for stored in (False, True):
            body, schema = variant_program(stored=stored, retained=True)
            with self.subTest(stored=stored):
                self.checked(body, schema)
                with self.assertRaises(Diagnostic) as caught:
                    self.checked(body, schema, single_owner_functions=['leaf'])
                self.assertEqual(caught.exception.code, 'S_SCOPE')
                self.assert_site(body, caught.exception, 'make')


if __name__ == '__main__':
    unittest.main()
