"""Exercise declaration binding only; these synthetic shapes do not admit Core."""
from itertools import product
from pathlib import Path
import unittest

from surface.compiler.byte_adapters import ByteAdapters
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.model import Token


PROVIDER = Path(__file__).parents[1] / 'libraries/word-spans/provider.vive'


def formal(name, kind, entry, ok, err):
    return dict(name=name, ty={'kind': kind}, entry=entry, ok=ok, err=err, loanFrom=None)


def interface(kind='span'):
    return dict(nominals=[], procedures=[dict(
        name='probe', params=[], keyParams=[], orderParams=[], formals=[
            formal('words', kind, True, True, True),
            formal('index', 'word', True, False, False),
            formal('value', 'word', False, True, True)])])


def bind(data=None, *, parameters=('index', 'words'), readonly='words', counts=(1, 1)):
    library = CoreLibrary.for_source(PROVIDER, interface() if data is None else data)
    return library.bind_word_span_outcome('probe', parameters, readonly, *counts)


class WordSpanBindings(unittest.TestCase):
    def test_exact_plan_keeps_parameter_order_output_masks_and_physical_kind(self):
        plan = bind()
        self.assertEqual(plan.inputs, ('index', 'words'))
        self.assertEqual(plan.formals, ('words', 'index', 'value'))
        self.assertEqual(plan.success, ('value',))
        self.assertEqual(plan.error, ('value',))
        self.assertEqual(plan.occupancy, ((True, True, True), (True, False, False), (False, True, True)))
        self.assertEqual(plan.readonly_inputs, ('words',))
        self.assertEqual(plan.readonly_types, (('words', 'span'),))

    def test_only_explicit_span_capability_enables_binding(self):
        controls = [dict(), dict(experimental_word_outcomes=True)]
        controls += [dict(experimental_word_outcomes=True, experimental_byte_views=byte,
                          source_byte_bindings=source) for byte, source in product((False, True), repeat=2)]
        for options in controls:
            with self.subTest(options=options):
                library = CoreLibrary(PROVIDER, interface(), **options)
                with self.assertRaisesRegex(ValueError, 'Source span binding option'):
                    library.bind_word_span_outcome('probe', ('index', 'words'), 'words', 1, 1)
        with self.assertRaisesRegex(ValueError, 'structured word outcomes'):
            CoreLibrary(PROVIDER, interface(), source_span_bindings=True)
        explicit = CoreLibrary(PROVIDER, interface(), experimental_word_outcomes=True,
                               source_span_bindings=True)
        self.assertEqual(explicit.bind_word_span_outcome('probe', ('index', 'words'), 'words', 1, 1), bind())
        # The separate byte binder must continue to reject this exact span.
        with self.assertRaises(ValueError):
            CoreLibrary.for_source(PROVIDER, interface()).bind_byte_outcome(
                'probe', ('index', 'words'), 'words', 1, 1)

    def test_wrong_root_kinds_and_additional_nonword_formals_refuse(self):
        kinds = [{'kind': kind} for kind in ('word', 'bytes', 'mutbytes', 'mutspan')]
        kinds += [{'kind': 'nominal', 'name': 'Words', 'arguments': []},
                  {'kind': 'span', 'elementDomain': 'Byte'}]
        for kind in kinds:
            data = interface(); data['procedures'][0]['formals'][0]['ty'] = kind
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                bind(data)
        for extra in (formal('other', 'span', True, True, True),
                      formal('out', 'span', False, True, False),
                      formal('bytes', 'bytes', True, True, True)):
            data = interface(); data['procedures'][0]['formals'].append(extra)
            with self.subTest(extra=extra), self.assertRaisesRegex(ValueError, 'one read-only span'):
                bind(data)

    def test_root_must_be_present_on_entry_and_both_ordinary_exits(self):
        for states in product((False, True), repeat=3):
            if all(states):
                continue
            data = interface()
            data['procedures'][0]['formals'][0].update(zip(('entry', 'ok', 'err'), states))
            with self.subTest(states=states), self.assertRaisesRegex(ValueError, 'retain its unborrowed'):
                bind(data)
        data = interface(); data['procedures'][0]['formals'][0]['entry'] = 1
        with self.assertRaises(ValueError):
            bind(data)

    def test_no_formal_can_hide_a_loan_or_paired_origin(self):
        for index, field, value in product(range(3), ('loanFrom', 'loanFromAny', 'pairedFrom'), ('root', [])):
            data = interface(); data['procedures'][0]['formals'][index][field] = value
            with self.subTest(formal=index, field=field, value=value), self.assertRaises(ValueError):
                bind(data)

    def test_generic_procedures_and_inexact_input_bindings_refuse(self):
        for field in ('params', 'keyParams', 'orderParams'):
            data = interface(); data['procedures'][0][field] = ['T']
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, 'generic Core calls'):
                bind(data)
        for parameters in (('index',), ('words',), ('words', 'index', 'extra'), ('words', 'words')):
            with self.subTest(parameters=parameters), self.assertRaisesRegex(ValueError, 'input names'):
                bind(parameters=parameters)
        with self.assertRaisesRegex(ValueError, 'retain its unborrowed'):
            bind(readonly='index')
        library = CoreLibrary.for_source(PROVIDER, interface())
        with self.assertRaises(ValueError):
            library.bind_word_span_outcome('missing', ('index', 'words'), 'words', 1, 1)
        data = interface(); data['procedures'][0]['name'] = 'surface_export'
        with self.assertRaisesRegex(ValueError, 'unreserved'):
            CoreLibrary.for_source(PROVIDER, data).bind_word_span_outcome(
                'surface_export', ('index', 'words'), 'words', 1, 1)

    def test_zero_to_three_fields_per_exit_and_exact_vacant_formal_coverage(self):
        for good, bad in product(range(4), repeat=2):
            data = interface(); proc = data['procedures'][0]
            proc['formals'] = proc['formals'][:2]
            proc['formals'] += [formal(f'ok{i}', 'word', False, True, False) for i in range(good)]
            proc['formals'] += [formal(f'err{i}', 'word', False, False, True) for i in range(bad)]
            with self.subTest(good=good, bad=bad):
                plan = bind(data, counts=(good, bad))
                self.assertEqual(plan.success, tuple(f'ok{i}' for i in range(good)))
                self.assertEqual(plan.error, tuple(f'err{i}' for i in range(bad)))
        for count in (-1, 4, True, False, 1.0, '1', None):
            for counts in ((count, 1), (1, count)):
                with self.subTest(counts=counts), self.assertRaisesRegex(ValueError, 'zero to three'):
                    bind(counts=counts)
        for counts in ((0, 1), (1, 0), (2, 1)):
            with self.subTest(counts=counts), self.assertRaisesRegex(ValueError, 'arity'):
                bind(counts=counts)
        data = interface(); data['procedures'][0]['formals'].append(formal('unused', 'word', False, False, False))
        with self.assertRaisesRegex(ValueError, 'arity'):
            bind(data)

    def test_span_adapter_forwards_the_descriptor_and_avoids_name_collisions(self):
        plan = bind(); token = Token('probe', 4, 2)
        adapters = ByteAdapters(('surface_span_outcome_1',))
        name = adapters.bind(plan, ('Err', 'Ok'), token)
        self.assertEqual(name, 'surface_span_outcome_2')
        self.assertEqual(adapters.bind(plan, ('Err', 'Ok'), token), name)
        lines, mapping = [], []
        adapters.append(lines, mapping)
        self.assertEqual(lines[0], 'private proc surface_span_outcome_2 in p0:word p1:span r0:word r1:word ok p0 p1 r0 r1 err p0 p1 r0 r1')
        self.assertIn('  call probe p1 a1 a2 -> selected refused', lines)
        self.assertNotIn(':bytes', '\n'.join(lines))
        for line in lines:
            operation = line.split()
            if operation and operation[0] in ('set', 'drop', 'move'):
                self.assertNotIn('p1', operation[1:])
        self.assertEqual(lines.count('  return ok'), 2)
        self.assertTrue(mapping)

    def test_legacy_byte_plan_and_complete_adapter_text_remain_unchanged(self):
        library = CoreLibrary.for_source(PROVIDER, interface('bytes'))
        plan = library.bind_byte_outcome('probe', ('index', 'words'), 'words', 1, 1)
        self.assertEqual(plan.readonly_types, ())
        adapters = ByteAdapters()
        name = adapters.bind(plan, ('Err', 'Ok'), Token('probe', 4, 2))
        self.assertEqual(name, 'surface_byte_outcome_1')
        expected = '''private proc surface_byte_outcome_1 in p0:word p1:bytes r0:word r1:word ok p0 p1 r0 r1 err p0 p1 r0 r1
  locals a1:word a2?:word
  set a1 p0
  call probe p1 a1 a2 -> selected refused
selected:
  set r0 1
  set r1 a2
  set a1 0
  drop a1
  drop a2
  return ok
refused:
  set r0 0
  set r1 a2
  set a1 0
  drop a1
  drop a2
  return ok
end
'''
        self.assertEqual('\n'.join(ByteAdapters.render(name, plan, ('Err', 'Ok'))), expected)
        # Equal logical outcomes with different physical kinds cannot share an adapter.
        span_name = adapters.bind(bind(), ('Err', 'Ok'), Token('probe', 4, 2))
        self.assertNotEqual(name, span_name)
        self.assertEqual(len(adapters.helpers), 2)


if __name__ == '__main__':
    unittest.main()
