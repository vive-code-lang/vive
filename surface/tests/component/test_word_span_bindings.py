"""Check borrowed declaration plans and the descriptors emitted at Source call sites."""
from itertools import product
from pathlib import Path
import unittest

from surface.tests.native import Provider, check, export, request


PROVIDER = Path(__file__).parents[1] / 'libraries/word-spans/provider.vive'


def formal(name, kind, entry, ok, err):
    return dict(name=name, ty={'kind': kind}, entry=entry, ok=ok, err=err, loanFrom=None)


def interface(kind='span'):
    return dict(nominals=[], procedures=[dict(
        name='probe', params=[], keyParams=[], orderParams=[], formals=[
            formal('words', kind, True, True, True),
            formal('index', 'word', True, False, False),
            formal('value', 'word', False, True, True)])])


def bind(data=None, *, parameters=('index', 'words'), readonly='words', counts=(1, 1),
         kind='span', name='probe', provider=None):
    if provider is None:
        provider = Provider.for_source(PROVIDER, interface() if data is None else data)
    args = [[n, {'kind': kind if n == readonly else 'word'}] for n in parameters]
    return request('provider-inquiry', path='', action='bind', providerInterface=provider.interface,
                   providerOptions=provider.options, callee=name, arguments=args,
                   successCount=counts[0], errorCount=counts[1])


class WordSpanBindings(unittest.TestCase):
    def test_exact_plan_keeps_parameter_order_output_masks_and_physical_kind(self):
        plan = bind()
        self.assertEqual(plan['inputs'], [1, 0])
        self.assertEqual([f['name'] for f in plan['formals']], ['words', 'index', 'value'])
        self.assertEqual(plan['ok']['outputs'], [2])
        self.assertEqual(plan['err']['outputs'], [2])
        self.assertEqual([(f['entry'], f['ok'], f['err']) for f in plan['formals']],
                         [(True, True, True), (True, False, False), (False, True, True)])
        self.assertEqual(plan['formals'][0]['ty'], {'kind':'span'})

    def test_only_explicit_span_capability_enables_binding(self):
        controls = [dict(), dict(experimental_word_outcomes=True)]
        controls += [dict(experimental_word_outcomes=True, experimental_byte_views=byte,
                          source_byte_bindings=source) for byte, source in product((False, True), repeat=2)]
        for options in controls:
            with self.subTest(options=options):
                library = Provider(PROVIDER, interface(), **options)
                with self.assertRaisesRegex(RuntimeError, 'structured word outcomes|Source span binding option'):
                    bind(provider=library)
        with self.assertRaisesRegex(RuntimeError, 'structured word outcomes'):
            bind(provider=Provider(PROVIDER, interface(), source_span_bindings=True))
        explicit = Provider(PROVIDER, interface(), experimental_word_outcomes=True,
                               source_span_bindings=True)
        self.assertEqual(bind(provider=explicit), bind())
        # The separate byte binder must continue to reject this exact span.
        with self.assertRaisesRegex(RuntimeError, 'requires span, got bytes'):
            bind(kind='bytes')

    def test_wrong_root_kinds_and_additional_nonword_formals_refuse(self):
        kinds = [{'kind': kind} for kind in ('word', 'bytes', 'mutbytes', 'mutspan')]
        kinds += [{'kind': 'nominal', 'name': 'Words', 'arguments': []},
                  {'kind': 'span', 'elementDomain': 'Byte'}]
        for kind in kinds:
            data = interface(); data['procedures'][0]['formals'][0]['ty'] = kind
            with self.subTest(kind=kind), self.assertRaises(RuntimeError):
                bind(data)
        for extra in (formal('other', 'span', True, True, True),
                      formal('out', 'span', False, True, False),
                      formal('bytes', 'bytes', True, True, True)):
            data = interface(); data['procedures'][0]['formals'].append(extra)
            with self.subTest(extra=extra), self.assertRaises(RuntimeError):
                bind(data)

    def test_root_must_be_present_on_entry_and_both_ordinary_exits(self):
        for states in product((False, True), repeat=3):
            if all(states):
                continue
            data = interface()
            data['procedures'][0]['formals'][0].update(zip(('entry', 'ok', 'err'), states))
            with self.subTest(states=states), self.assertRaises(RuntimeError):
                bind(data)
        data = interface(); data['procedures'][0]['formals'][0]['entry'] = 1
        with self.assertRaises(RuntimeError):
            bind(data)

    def test_no_formal_can_hide_a_loan_or_paired_origin(self):
        for index, field, value in product(range(3), ('loanFrom', 'loanFromAny', 'pairedFrom'), ('root', [])):
            data = interface(); data['procedures'][0]['formals'][index][field] = value
            with self.subTest(formal=index, field=field, value=value), self.assertRaises(RuntimeError):
                bind(data)

    def test_generic_procedures_and_inexact_input_bindings_refuse(self):
        for field in ('params', 'keyParams', 'orderParams'):
            data = interface(); data['procedures'][0][field] = ['T']
            with self.subTest(field=field), self.assertRaises(RuntimeError):
                bind(data)
        for parameters in (('index',), ('words',), ('words', 'index', 'extra'), ('words', 'words')):
            with self.subTest(parameters=parameters), self.assertRaises(RuntimeError):
                bind(parameters=parameters)
        with self.assertRaisesRegex(RuntimeError, 'requires word, got span'):
            bind(readonly='index')
        library = Provider.for_source(PROVIDER, interface())
        with self.assertRaisesRegex(RuntimeError, 'no public Core procedure'):
            bind(provider=library, name='missing')
        data = interface(); data['procedures'][0]['name'] = 'surface_export'
        with self.assertRaisesRegex(RuntimeError, 'reserved'):
            bind(data, name='surface_export')

    def test_zero_to_three_fields_per_exit_and_exact_vacant_formal_coverage(self):
        for good, bad in product(range(4), repeat=2):
            data = interface(); proc = data['procedures'][0]
            proc['formals'] = proc['formals'][:2]
            proc['formals'] += [formal(f'ok{i}', 'word', False, True, False) for i in range(good)]
            proc['formals'] += [formal(f'err{i}', 'word', False, False, True) for i in range(bad)]
            with self.subTest(good=good, bad=bad):
                plan = bind(data, counts=(good, bad))
                self.assertEqual([plan['formals'][i]['name'] for i in plan['ok']['outputs']],
                                 [f'ok{i}' for i in range(good)])
                self.assertEqual([plan['formals'][i]['name'] for i in plan['err']['outputs']],
                                 [f'err{i}' for i in range(bad)])
        for count in (-1, 4, True, False, 1.5, '1', None):
            for counts in ((count, 1), (1, count)):
                with self.subTest(counts=counts), self.assertRaises(RuntimeError):
                    bind(counts=counts)
        for counts in ((0, 1), (1, 0), (2, 1)):
            with self.subTest(counts=counts), self.assertRaisesRegex(RuntimeError, 'output words'):
                bind(counts=counts)
        data = interface(); data['procedures'][0]['formals'].append(formal('unused', 'word', False, False, False))
        with self.assertRaises(RuntimeError):
            bind(data)

    def test_borrowed_calls_preserve_exact_physical_carrier_and_argument_order(self):
        for kind, source_type, other in [('span', 'Words', 'bytes'), ('bytes', 'Bytes', 'span')]:
            source = f"""module borrowed;
domain N=0..9;
sum Answer {{ Err(N), Ok(N) }}
probe(index:N,view words:{source_type})->Answer;
pub run(view words:{source_type}, index:N)->Answer {{ return probe(index, words); }}
"""
            provider = Provider.for_source(PROVIDER, interface(kind))
            program = check(source, provider, source_profile='readonly-bytes')
            for calls in ('shared', 'inline'):
                with self.subTest(kind=kind, calls=calls):
                    core, mapping = export(program, 'run', calls=calls)
                    line, = [line for line in core.splitlines() if 'call probe ' in line]
                    descriptor, index, value = line.split('->')[0].split()[2:]
                    self.assertEqual(len({descriptor, index, value}), 3)
                    self.assertIn(f'{descriptor}:{kind}', core)
                    self.assertNotIn(f':{other}', core)
                    for row in core.splitlines():
                        op = row.split()
                        if op and op[0] in ('drop', 'set', 'move'):
                            self.assertNotIn(descriptor, op[1:])
                    self.assertTrue(mapping)


if __name__ == '__main__':
    unittest.main()
