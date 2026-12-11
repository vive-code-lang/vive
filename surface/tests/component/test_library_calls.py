"""Profile rejection and binding stability independent of native execution."""
from copy import deepcopy
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, Provider, bind_inputs, check, export

LIBRARY = Path(__file__).parents[1] / 'libraries/library.vive'
SOURCE = 'module x; domain N=0..7; read(n:N)->Result[N,N]; pub main(n:N)->Result[N,N]{return read(n);}'


def interface():
    def formal(name, occupancy):
        return dict(name=name, ty={'kind': 'word'}, loanFrom=None,
                    **dict(zip(('entry', 'ok', 'err'), occupancy)))
    return {'procedures': [dict(name='read', params=[], keyParams=[], orderParams=[],
        formals=[formal('out', (False, True, True)), formal('n', (True, True, True))])],
        'nominals': []}


def binding(data, *, callee='read', singletons=(None, None)):
    names = ('Good', 'Bad')
    domains = ''.join(f'domain {name}={value}..{value};' if value is not None else f'domain {name}=0..7;'
                      for name, value in zip(names, singletons))
    source = SOURCE.replace('read(', callee + '(').replace('domain N=0..7;', 'domain N=0..7;' + domains)
    source = source.replace('Result[N,N]', 'Result[Good,Bad]')
    return check(source, Provider(LIBRARY, data)).observation['providers'][callee]


class LibraryCalls(unittest.TestCase):
    def refused(self, data, **options):
        with self.assertRaises(Diagnostic) as caught:
            binding(data, **options)
        self.assertEqual(caught.exception.code, 'S_LIBRARY')

    def test_query_cannot_silently_erase_nonword_or_loan_types(self):
        for field, value in (('ty', {'kind': 'owner'}), ('ty', {'kind': 'ref', 'element': {'kind': 'word'}}),
                             ('loanFrom', 'n')):
            data = interface(); data['procedures'][0]['formals'][0][field] = value
            with self.subTest(field=field, value=value):
                self.refused(data)

    def test_packed_provider_types_keep_layout_and_write_permission(self):
        source = SOURCE.replace('n:N', 'view n:Bytes')
        for kind in ('bytes<u24be>', 'mutbytes<Packet>'):
            with self.subTest(kind=kind):
                data = interface()
                data['procedures'][0]['formals'][1]['ty'] = {'kind': kind}
                with self.assertRaisesRegex(Diagnostic, f'requires {kind}, got bytes'):
                    check(source, Provider.for_source(LIBRARY, data), source_profile='readonly-bytes')

    def test_copied_word_inputs_can_be_consumed_independently_on_each_exit(self):
        for ok, err in ((True, True), (True, False), (False, True), (False, False)):
            data = interface(); data['procedures'][0]['formals'][1].update(ok=ok, err=err)
            plan = binding(data)
            occupancy = [tuple(f[edge] for edge in ('entry', 'ok', 'err')) for f in plan['formals']]
            self.assertEqual(occupancy, [(False, True, True), (True, ok, err)])
            self.assertEqual((plan['inputs'], plan['ok']['outputs'], plan['err']['outputs']), ([1], [0], [0]))

    def test_unaccounted_formals_and_missing_payloads_reject(self):
        variants = []
        data = interface(); data['procedures'][0]['formals'].pop(0)
        variants.append(data)
        data = interface(); extra = deepcopy(data['procedures'][0]['formals'][0])
        extra.update(name='unused', ok=False, err=False)
        data['procedures'][0]['formals'].append(extra); variants.append(data)
        for data in variants:
            with self.subTest(data=data):
                self.refused(data)

    def test_generic_or_reserved_entry_cannot_bind(self):
        for field in ('params', 'keyParams', 'orderParams'):
            data = interface(); data['procedures'][0][field] = ['T']
            with self.subTest(field=field):
                self.refused(data)
        data = interface(); data['procedures'][0]['name'] = 'surface_export'
        self.refused(data, callee='surface_export')

    def test_instance_and_input_diagnostics_identify_a_callable_binding(self):
        data = interface()
        proc = data['procedures'][0]
        proc['params'] = ['T', 'U']
        proc['formals'][1]['name'] = 'operand'
        library = Provider(LIBRARY, data)
        with self.assertRaises(Diagnostic) as caught:
            check(SOURCE.replace('Result[N,N];', 'Result[N,N] =\n    read[word];'), library)
        self.assertIn('= read[word,word]', caught.exception.message)
        self.assertEqual((caught.exception.token.line, caught.exception.token.column), (2, 5))
        source = SOURCE.replace('Result[N,N];', 'Result[N,N] = read[word,word];')
        with self.assertRaises(Diagnostic) as caught:
            check(source, library)
        self.assertIn('operand', caught.exception.message)
        program = check(source.replace('read(n:N)', 'read(operand:N)'), library)
        self.assertEqual(program.observation['providers']['read']['inputs'], [1])

    def test_plan_copies_facts_and_preserves_checked_order(self):
        data = interface(); plan = binding(data)
        data['procedures'][0]['formals'].clear()
        self.assertEqual([f['name'] for f in plan['formals']], ['out', 'n'])
        self.assertEqual(plan['inputs'], [1])
        self.assertEqual((plan['ok']['outputs'], plan['err']['outputs']), ([0], [0]))

    def test_zero_singleton_is_not_missing_information(self):
        data = interface(); data['procedures'][0]['formals'].pop(0)
        for constants in ((None, 0), (5, None)):
            with self.subTest(constants=constants):
                self.refused(data, singletons=constants)
        plan = binding(data, singletons=(5, 0))
        self.assertEqual([plan[e] for e in ('ok', 'err')],
                         [{'outputs': [], 'singleton': 5}, {'outputs': [], 'singleton': 0}])

    def test_present_singleton_words_are_not_replaced(self):
        plan = binding(interface(), singletons=(5, 0))
        self.assertEqual([plan[e] for e in ('ok', 'err')], [{'outputs': [0], 'singleton': None}] * 2)

    def test_standalone_mode_rejects_the_unimplemented_connector(self):
        checked = check(SOURCE, Provider(LIBRARY, interface()))
        with self.assertRaises(Diagnostic) as caught:
            bind_inputs(checked, 'main', [0])
        self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')

    def test_shared_helper_cannot_shadow_an_imported_procedure(self):
        data = interface(); imported = deepcopy(data['procedures'][0]); imported['name'] = 'surface_fn_1'
        data['procedures'].append(imported)
        source = SOURCE.replace('return read(n);', 'return helper(n);') + ' helper(n:N)->Result[N,N]{return read(n);}'
        checked = check(source, Provider(LIBRARY, data))
        generated, _ = export(checked, 'main', calls="shared")
        self.assertIn('proc surface_fn_2 ', generated)
        self.assertNotIn('proc surface_fn_1 ', generated)


if __name__ == '__main__':
    unittest.main()
