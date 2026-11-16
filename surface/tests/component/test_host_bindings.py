"""Independent declaration-shape controls, not Core or native admission."""
from copy import deepcopy
from itertools import product
from pathlib import Path
import unittest

from surface.tests.native import Provider, request


PROVIDER = Path(__file__).parents[1] / 'host-ordering/provider.vive'


def interface():
    return dict(nominals=[dict(name=name, params=[], resource=False, hostOwned=False,
                              hostView=True, constructible=True, anchor=None, fields=[])
                          for name in ('Order', 'Index')],
                procedures=[dict(name='choose', params=[], keyParams=[], orderParams=[], formals=[
                    dict(name=name, ty={'kind': 'host-record', 'name': kind},
                         entry=True, ok=True, err=True, valueInput=True, loanFrom=None)
                    for name, kind in (('order', 'Order'), ('index', 'Index'))] + [
                    dict(name='key', ty={'kind': 'word'}, entry=True, ok=False, err=False, loanFrom=None),
                    dict(name='out', ty={'kind': 'word'}, entry=False, ok=True, err=True, loanFrom=None)])])


def bind(data=None, *, name='choose', parameters=('index', 'key', 'order'),
         host_inputs=(('index', 'Index'), ('order', 'Order')), success_count=1, error_count=1,
         provider=None):
    if provider is None:
        provider = Provider.for_source(PROVIDER, interface() if data is None else data)
    types = dict(host_inputs)
    args = [[n, {'kind': 'host-record', 'name': types[n]} if n in types else {'kind': 'word'}]
            for n in parameters]
    return request('provider-inquiry', path='', action='bind', providerInterface=provider.interface,
                   providerOptions=provider.options, callee=name, arguments=args,
                   successCount=success_count, errorCount=error_count)


class HostBindings(unittest.TestCase):
    def test_exact_plan_preserves_source_and_core_order_and_both_exit_outputs(self):
        plan = bind()
        names = [f['name'] for f in plan['formals']]
        self.assertEqual(names, ['order', 'index', 'key', 'out'])
        self.assertEqual(plan['inputs'], [1, 2, 0])
        self.assertEqual([f['ty'] for f in plan['formals'][:2]],
                         [{'kind': 'host-record', 'name': 'Order'}, {'kind': 'host-record', 'name': 'Index'}])
        self.assertEqual([f['valueInput'] for f in plan['formals'][:2]], [True, True])
        self.assertEqual(plan['ok']['outputs'], [3])
        self.assertEqual(plan['err']['outputs'], [3])
        self.assertEqual([(f['entry'], f['ok'], f['err']) for f in plan['formals']],
                         [(True, True, True), (True, True, True), (True, False, False), (False, True, True)])

    def test_raw_word_byte_and_span_flags_do_not_grant_host_binding(self):
        for byte, span, internal in product((False, True), repeat=3):
            provider = Provider(PROVIDER, interface(), experimental_word_outcomes=True,
                                   source_byte_bindings=byte, source_span_bindings=span,
                                   experimental_byte_views=internal)
            with self.subTest(byte=byte, span=span, internal=internal), self.assertRaisesRegex(RuntimeError, 'Source host binding option'):
                bind(provider=provider, parameters=('order', 'index', 'key'))
        with self.assertRaisesRegex(RuntimeError, 'structured word outcomes'):
            bind(provider=Provider(PROVIDER, interface(), source_host_bindings=True))

    def test_every_host_mask_and_val_fact_is_exact_and_retained(self):
        for field, value in product(('entry', 'ok', 'err', 'valueInput'), (False, None, 1, 'true')):
            data = interface(); data['procedures'][0]['formals'][0][field] = value
            with self.subTest(field=field, value=value), self.assertRaises(RuntimeError):
                bind(data)

    def test_host_nominal_identity_and_all_nonword_formals_are_exact(self):
        for ty in ({'kind': 'host-record', 'name': 'Index'}, {'kind': 'nominal', 'name': 'Order', 'arguments': []},
                   {'kind': 'bytes'}, {'kind': 'span'}, {'kind': 'word'},
                   {'kind': 'host-record', 'name': 'Order', 'arguments': []}):
            data = interface(); data['procedures'][0]['formals'][0]['ty'] = ty
            with self.subTest(ty=ty), self.assertRaises(RuntimeError): bind(data)
        for pairs in ((), (('order', 'Order'),), (('order', 'Order'), ('index', 'Order')),
                      (('order', 'Order'), ('index', 'Index'), ('key', 'Order'))):
            with self.subTest(pairs=pairs), self.assertRaises(RuntimeError): bind(host_inputs=pairs)

    def test_old_or_ordinary_nominal_metadata_cannot_substitute_for_host_authority(self):
        for index in (0, 1):
            for value in (None, False, 1, 'true'):
                data = interface(); data['nominals'][index]['hostView'] = value
                with self.subTest(index=index, value=value), self.assertRaises(RuntimeError): bind(data)
            data = interface(); del data['nominals'][index]['hostView']
            with self.assertRaises(RuntimeError): bind(data)

    def test_no_formal_can_hide_a_loan_or_ambiguous_name(self):
        for index, field in product(range(4), ('loanFrom', 'loanFromAny', 'pairedFrom')):
            data = interface(); data['procedures'][0]['formals'][index][field] = []
            with self.subTest(index=index, field=field), self.assertRaises(RuntimeError): bind(data)
        data = interface(); data['procedures'][0]['formals'].append(deepcopy(data['procedures'][0]['formals'][-1]))
        with self.assertRaises(RuntimeError): bind(data)
        data = interface(); data['procedures'].append(deepcopy(data['procedures'][0]))
        data['procedures'][-1]['formals'][-1]['ok'] = False
        with self.assertRaisesRegex(RuntimeError, 'ambiguous Core procedure'): bind(data)

    def test_single_root_and_distinct_or_nullary_outputs(self):
        for good, bad in product(range(4), repeat=2):
            data = interface(); proc = data['procedures'][0]
            proc['formals'] = [proc['formals'][0], proc['formals'][2]]
            for prefix, count in [('ok', good), ('err', bad)]:
                proc['formals'] += [dict(name=prefix+str(i), ty={'kind': 'word'}, entry=False,
                                        ok=prefix == 'ok', err=prefix == 'err', loanFrom=None)
                                    for i in range(count)]
            with self.subTest(good=good, bad=bad):
                plan = bind(data, parameters=('key', 'order'), host_inputs=(('order', 'Order'),),
                            success_count=good, error_count=bad)
                self.assertEqual([plan['formals'][i]['name'] for i in plan['ok']['outputs']],
                                 ['ok'+str(i) for i in range(good)])
                self.assertEqual([plan['formals'][i]['name'] for i in plan['err']['outputs']],
                                 ['err'+str(i) for i in range(bad)])

    def test_generics_exact_inputs_and_selected_output_arity_stay_authoritative(self):
        for field in ('params', 'keyParams', 'orderParams'):
            data = interface(); data['procedures'][0][field] = ['T']
            with self.subTest(field=field), self.assertRaises(RuntimeError): bind(data)
        for inputs in (('order', 'index'), ('order', 'order', 'key'), ('order', 'index', 'key', 'extra')):
            with self.subTest(inputs=inputs), self.assertRaises(RuntimeError): bind(parameters=inputs)
        for count in (-1, 4, True, '1', 1.5, None):
            with self.subTest(count=count), self.assertRaises(RuntimeError): bind(success_count=count)
        for counts in ((0, 1), (1, 0), (2, 1)):
            with self.subTest(counts=counts), self.assertRaisesRegex(RuntimeError, 'output words'):
                bind(success_count=counts[0], error_count=counts[1])
        for name in ('missing', 'surface_export'):
            data = interface()
            if name == 'surface_export': data['procedures'][0]['name'] = name
            with self.subTest(name=name), self.assertRaises(RuntimeError): bind(data, name=name)


if __name__ == '__main__':
    unittest.main()
