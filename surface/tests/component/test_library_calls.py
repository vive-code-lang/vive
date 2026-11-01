"""Profile rejection and binding stability independent of native execution."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from compiler.core_calls import CoreLibrary
from compiler.frontend import Checked, Diagnostic, Emitter
from compiler.shared import emit_shared

LIBRARY = Path(__file__).parents[1] / 'libraries/library.vive'
SOURCE = 'module x; domain N=0..7; read(n:N)->Result[N,N]; pub main(n:N)->Result[N,N]{return read(n);}'


def interface():
    def formal(name, occupancy):
        return dict(name=name, ty={'kind': 'word'}, loanFrom=None,
                    **dict(zip(('entry', 'ok', 'err'), occupancy)))
    return {'procedures': [dict(name='read', params=[], keyParams=[], orderParams=[],
        formals=[formal('out', (False, True, True)), formal('n', (True, True, True))])],
        'nominals': []}


class LibraryCalls(unittest.TestCase):
    def test_query_cannot_silently_erase_nonword_or_loan_types(self):
        for field, value in (('ty', {'kind': 'owner'}), ('ty', {'kind': 'ref', 'element': {'kind': 'word'}}),
                             ('loanFrom', 'n')):
            data = interface(); data['procedures'][0]['formals'][0][field] = value
            with self.subTest(field=field, value=value), self.assertRaises(ValueError):
                CoreLibrary(LIBRARY, data).bind('read', ['n'])

    def test_copied_word_inputs_can_be_consumed_independently_on_each_exit(self):
        for ok, err in ((True,True),(True,False),(False,True),(False,False)):
            data = interface(); data['procedures'][0]['formals'][1].update(ok=ok,err=err)
            bound = CoreLibrary(LIBRARY,data).bind('read',['n'])
            self.assertEqual(bound.occupancy,((False,True,True),(True,ok,err)))
            self.assertEqual((bound.inputs,bound.success,bound.error),(('n',),'out','out'))

    def test_unaccounted_formals_and_missing_payloads_reject(self):
        variants = []
        data = interface(); data['procedures'][0]['formals'].pop(0)
        variants.append(data)
        data = interface(); extra = deepcopy(data['procedures'][0]['formals'][0])
        extra.update(name='unused', ok=False, err=False)
        data['procedures'][0]['formals'].append(extra); variants.append(data)
        for data in variants:
            with self.subTest(data=data), self.assertRaises(ValueError):
                CoreLibrary(LIBRARY, data).bind('read', ['n'])

    def test_generic_or_reserved_entry_cannot_bind(self):
        for field in ('params', 'keyParams', 'orderParams'):
            data = interface(); data['procedures'][0][field] = ['T']
            with self.subTest(field=field), self.assertRaises(ValueError):
                CoreLibrary(LIBRARY, data).bind('read', ['n'])
        data = interface(); data['procedures'][0]['name'] = 'surface_export'
        with self.assertRaises(ValueError):
            CoreLibrary(LIBRARY, data).bind('surface_export', ['n'])

    def test_plan_copies_facts_and_preserves_checked_order(self):
        data = interface(); bound = CoreLibrary(LIBRARY, data).bind('read', ['n'])
        data['procedures'][0]['formals'].clear()
        self.assertEqual(bound.formals, ('out', 'n'))
        self.assertEqual(bound.inputs, ('n',))
        self.assertEqual((bound.success, bound.error), ('out', 'out'))

    def test_zero_singleton_is_not_missing_information(self):
        data = interface(); data['procedures'][0]['formals'].pop(0)
        library = CoreLibrary(LIBRARY, data)
        for constants in ((None, 0), (5, None)):
            with self.subTest(constants=constants), self.assertRaises(ValueError):
                library.bind('read', ['n'], constants)
        bound = library.bind('read', ['n'], (5, 0))
        self.assertEqual((bound.success, bound.error, bound.constants), (None, None, (5, 0)))

    def test_present_singleton_words_are_not_replaced(self):
        bound = CoreLibrary(LIBRARY, interface()).bind('read', ['n'], (5, 0))
        self.assertEqual(bound.constants, (None, None))
        self.assertEqual((bound.success, bound.error), ('out', 'out'))

    def test_standalone_mode_rejects_the_unimplemented_connector(self):
        checked = Checked(SOURCE, CoreLibrary(LIBRARY, interface()))
        with self.assertRaises(Diagnostic) as caught:
            Emitter(checked).program('main', [0])
        self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')

    def test_shared_helper_cannot_shadow_an_imported_procedure(self):
        data = interface(); imported = deepcopy(data['procedures'][0]); imported['name'] = 'surface_fn_1'
        data['procedures'].append(imported)
        source = SOURCE.replace('return read(n);', 'return helper(n);') + ' helper(n:N)->Result[N,N]{return read(n);}'
        checked = Checked(source, CoreLibrary(LIBRARY, data))
        generated, _ = emit_shared(checked, 'main')
        self.assertIn('proc surface_fn_2 ', generated)
        self.assertNotIn('proc surface_fn_1 ', generated)


if __name__ == '__main__':
    unittest.main()
