"""Closed one-owner restrictions preserve ordinary Source custody precedence.

CoreLibrary fixtures below are controlled declaration metadata, never actual
provider admission. Variant/transition closure controls are explicitly walk-only
or pure typed-metadata controls; they claim no matched Source/native success.
"""
from copy import deepcopy
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from surface.compiler.checking import Checked
from surface.compiler.core_calls import CoreLibrary, OwnerCall, VariantCall
from surface.compiler.model import Binding, Diagnostic, Function, Node, ResultType, SumType, Token, Type
from surface.compiler.ownership import check_ownership, _typed_owner_producers
from surface.tests.component.test_nested_owners import HERE, interface
from surface.tests.component.test_transition_bindings import bind as transition_plan, interface as transition_interface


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


def token(text, line=1):
    return Token(text, line, 1)


def metadata_graph(*, stored=False, pair=False, retaining=False, both=False):
    """A complete custody walk over manual typed Nodes, not Source admission.

    A variant producer owns zero or one/two Lease payloads. A scalar leaf
    settles them, relay calls leaf, and run retains its incoming owner.
    """
    choice = SumType('Choice', (('Full', ('Lease',) * (2 if pair else 1)),
                                ('Empty', ('Lease',) if both else ())))
    make = VariantCall('make', (), ('out',), 'out', 'OpaqueChoice', False, choice.variants())
    close = OwnerCall('finish', ('h',), ('h',), None, None, (), (0, 0), 'h', 'Lease', 'take')
    held = Binding('held', token('held'), Type('Lease'))
    owners = [Binding('payload' + str(i), token('payload' + str(i)), Type('Lease'))
              for i in range(2 if pair else 1)]

    def call(name, kind, children=(), line=1):
        return Node('call', token(name, line), value=name, children=list(children), type=Type(kind))

    def returned(value=None):
        return Node('return', token('return'), children=[value or Node('int', token('0'), value=0, type=Type('Value'))])

    def settle(bindings):
        return [Node('bind', token('done' + str(i)), binding=Binding('done' + str(i), token('done'), Type(ResultType('Value', 'Code'))),
                     children=[call('finish', ResultType('Value', 'Code'),
                                    [Node('name', b.token, value=b.name, binding=b, type=b.type)])])
                for i, b in enumerate(reversed(bindings))]
    value = call('make', choice, line=20)
    variant_bindings = {}
    prefix = []
    if stored:
        saved = Binding('saved', token('saved', 19), Type(choice))
        prefix = [Node('bind', saved.token, binding=saved, children=[value])]
        variant_bindings[saved] = make
        value = Node('name', saved.token, value=saved.name, binding=saved, type=saved.type)
    matched = Node('match', token('match'), children=[value], value=[
        Node('arm', token('Full'), binding=tuple(owners), children=[*settle(owners), returned()]),
        Node('arm', token('Empty'), binding=(), children=[returned()])])
    if both:
        other = Binding('other', token('other'), Type('Lease'))
        matched.value[1].binding = (other,)
        matched.value[1].children = [*settle((other,)), returned()]
    leaf = Function('leaf', token('leaf'), False, [], 'Value', [*prefix, matched])
    relay = Function('relay', token('relay'), False, [], 'Value', [returned(call('leaf', 'Value'))])
    if retaining:
        # A normal retained-only helper is not an owner producer.
        leaf.body = [returned()]
    run = Function('run', token('run'), False, [(held.token, token('Lease'))], 'Value',
                   [returned(call('relay', 'Value', line=30))], bindings=[held], parameter_types=[held.type])
    functions = {f.name: f for f in (leaf, relay, run)}
    graph = SimpleNamespace(functions=functions, externals={'make': make, 'finish': close},
        resources={'Lease': None}, pending_resources=set(), operation_sinks={}, operation_functions=set(),
        operation_roots=set(), variant_bindings=variant_bindings, single_owner_functions=(),
        calls={'leaf': set() if retaining else {'make', 'finish'}, 'relay': {'leaf'}, 'run': {'relay'}})
    graph.owns = lambda kind: Checked.owns(graph, kind)
    return graph


class SingleOwnerProfile(unittest.TestCase):
    def setUp(self):
        guard = patch('subprocess.Popen', side_effect=AssertionError('Source-only test launched a process'))
        guard.start()
        self.addCleanup(guard.stop)

    def checked(self, body, **kwargs):
        return Checked(PREFIX + body, CoreLibrary(HERE / 'library.vive', interface()), **kwargs)

    def test_default_keeps_existing_two_owner_profile(self):
        ordinary = self.checked(NESTED)
        self.assertEqual(ordinary.single_owner_functions, frozenset())
        check_ownership(deepcopy(ordinary))
        selected_elsewhere = self.checked(NESTED + 'idle()->Value{return 0;}', single_owner_functions={'idle'})
        self.assertTrue(selected_elsewhere._ownership_validated)

    def test_direct_second_acquisition_selects_call_only_after_normal_custody(self):
        with self.assertRaises(Diagnostic) as caught:
            self.checked(NESTED, single_owner_functions=('run',))
        self.assertEqual(caught.exception.code, 'S_SCOPE')
        self.assertEqual(caught.exception.token.text, 'open_inner')

    def test_one_simultaneous_owner_is_not_a_total_acquisition_limit(self):
        checked = self.checked(SEQUENTIAL, single_owner_functions={'run'})
        self.assertEqual(checked.single_owner_functions, frozenset({'run'}))
        check_ownership(deepcopy(checked))

    def test_stored_profile_and_explicit_planning_names_only_add_restrictions(self):
        ordinary = self.checked(NESTED)
        with self.assertRaises(Diagnostic) as caught:
            check_ownership(ordinary, single_owner_functions=frozenset({'run'}))
        self.assertEqual(caught.exception.code, 'S_SCOPE')
        ordinary.single_owner_functions = frozenset({'run'})
        with self.assertRaises(Diagnostic) as caught:
            check_ownership(ordinary, single_owner_functions=())
        self.assertEqual(caught.exception.code, 'S_SCOPE')

    def test_later_ordinary_owner_loss_wins_over_collected_profile_error(self):
        source = NESTED.replace('a:=finish(inner);b:=finish(outer);', 'a:=finish(inner);')
        with self.assertRaises(Diagnostic) as caught:
            self.checked(source, single_owner_functions={'run'})
        self.assertEqual(caught.exception.code, 'S_RESOURCE')
        self.assertIn('return', caught.exception.message)
        # Whole-graph validation is mandatory, including an unused later body.
        source = NESTED + '''unused(edit owner:Lease)->Result[Value,Code] {
          match open_inner(){Err(e)=>{return Err(e);}Ok(inner)=>{return Ok(0);}}
        }'''
        with self.assertRaises(Diagnostic) as caught:
            self.checked(source, single_owner_functions={'run'})
        self.assertEqual(caught.exception.code, 'S_RESOURCE')

    def test_type_error_wins_before_any_ownership_selection(self):
        source = NESTED.replace('return Ok(7);', 'return Ok(absent);')
        with self.assertRaises(Diagnostic) as caught:
            self.checked(source, single_owner_functions={'run'})
        self.assertEqual(caught.exception.code, 'S_NAME')

    def test_acquiring_scalar_helper_keeps_original_resource_cause(self):
        helper = '''acquire_scalar()->Result[Value,Code]{
          match open_inner(){Err(e)=>{return Err(e);}Ok(h)=>{done:=finish(h);return Ok(0);}}
        }
        relay()->Result[Value,Code]{return acquire_scalar();}
        '''
        source = SEQUENTIAL.replace('done:=finish(outer);', 'work:=relay();done:=finish(outer);')
        with self.assertRaises(Diagnostic) as caught:
            self.checked(helper + source, single_owner_functions={'run'})
        self.assertEqual(caught.exception.code, 'S_RESOURCE')
        self.assertEqual(caught.exception.token.text, 'relay')
        self.assertIn('acquiring another owner', caught.exception.message)
        # The same helper is legal once the caller's exact owner is consumed.
        after = SEQUENTIAL.replace('done:=finish(outer);', 'done:=finish(outer);work:=relay();')
        self.checked(helper + after, single_owner_functions={'run'})

    def test_profile_names_are_closed_internal_data(self):
        for bad in ('run', ['run'], ('absent',), (object(),), lambda: ('run',)):
            with self.subTest(value=type(bad).__name__), self.assertRaises(ValueError):
                self.checked(SEQUENTIAL, single_owner_functions=bad)
        prepared = object.__new__(Checked)
        prepared._prepare(PREFIX + SEQUENTIAL, CoreLibrary(HERE / 'library.vive', interface()))
        self.assertEqual(prepared.single_owner_functions, ())
        self.assertFalse(prepared._ownership_validated)

    def test_metadata_only_variant_helper_closure_is_transitive_and_not_an_acquire(self):
        for stored in (False, True):
            graph = metadata_graph(stored=stored)
            check_ownership(graph)
            with self.subTest(stored=stored), self.assertRaises(Diagnostic) as caught:
                check_ownership(graph, single_owner_functions={'run'})
            self.assertEqual(caught.exception.code, 'S_SCOPE')
            self.assertEqual(caught.exception.token.text, 'relay')
        graph = metadata_graph(retaining=True)
        check_ownership(graph, single_owner_functions={'run'})

    def test_metadata_only_stored_alternative_and_selected_payloads_count_owner_duties(self):
        for stored in (False, True):
            graph = metadata_graph(stored=stored, pair=True)
            # Two owners in one alternative are ordinary walk-only metadata;
            # neither an empty alternate arm nor a single stored Binding is one duty.
            check_ownership(graph)
            with self.subTest(stored=stored), self.assertRaises(Diagnostic) as caught:
                check_ownership(graph, single_owner_functions={'leaf'})
            self.assertEqual(caught.exception.code, 'S_SCOPE')
        # One owner per alternative: use max, not the sum of alternatives.
        graph = metadata_graph(stored=True, both=True)
        check_ownership(graph, single_owner_functions={'leaf'})

    def test_metadata_only_direct_variant_cannot_add_a_second_live_duty(self):
        for stored in (False, True):
            graph = metadata_graph(stored=stored)
            leaf = graph.functions['leaf']
            held = Binding('held', token('held'), Type('Lease'))
            leaf.params, leaf.bindings, leaf.parameter_types = [(held.token, token('Lease'))], [held], [held.type]
            # Isolate this complete walk; do not offer an arity-invalid caller.
            graph.functions, graph.calls = {'leaf': leaf}, {'leaf': {'make', 'finish'}}
            check_ownership(graph)
            with self.subTest(stored=stored), self.assertRaises(Diagnostic) as caught:
                check_ownership(graph, single_owner_functions={'leaf'})
            self.assertEqual(caught.exception.code, 'S_SCOPE')
            self.assertEqual(caught.exception.token.text, 'make')

    def test_metadata_only_transition_plan_and_resolved_result_seeds(self):
        graph = metadata_graph(retaining=True)
        # These pure closure controls intentionally claim no complete matched
        # Source program; the real TransitionCall is bound from controlled metadata.
        graph.externals = {'step': transition_plan(transition_interface())}
        graph.calls = {'leaf': {'step'}, 'relay': {'leaf'}, 'run': {'relay'}}
        self.assertEqual(_typed_owner_producers(graph, set()), {'step', 'leaf', 'relay', 'run'})
        graph.externals = {}
        graph.functions['leaf'].result = ResultType('Lease', 'Code')
        graph.calls['leaf'] = set()
        self.assertEqual(_typed_owner_producers(graph, set()), {'leaf', 'relay', 'run'})
        graph.functions['leaf'].result = SumType('TypedOnly', (('A', ('Lease',)), ('B', ())))
        self.assertEqual(_typed_owner_producers(graph, set()), {'leaf', 'relay', 'run'})
        graph.functions['leaf'].result = 'Value'
        graph.optional_summary = {'leaf': {'owner_type': 'Lease', 'width': 0}}
        self.assertEqual(_typed_owner_producers(graph, set()), set())


if __name__ == '__main__':
    unittest.main()
