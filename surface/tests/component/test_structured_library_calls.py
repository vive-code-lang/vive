"""Internal structured word calls preserve exits, all payload guards and old gates."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, Provider, check, export, request

HERE = Path(__file__).parents[1] / 'libraries/multi-output'


def interface():
    def formal(name, states):
        return dict(name=name, ty=dict(kind='word'), loanFrom=None,
                    **dict(zip(('entry', 'ok', 'err'), states)))
    return dict(nominals=[], procedures=[dict(name='triple', params=[], keyParams=[], orderParams=[],
        formals=[formal('n', (True, True, True)), formal('mode', (True, True, True)),
                 *(formal(n, (False, True, False)) for n in ('a', 'b', 'c'))])])


def library(data=None, enabled=True):
    return Provider(HERE/'provider.vive', interface() if data is None else data,
                       experimental_word_outcomes=enabled)


def source():
    return (HERE/'program.vive').read_text()


class StructuredLibraryCalls(unittest.TestCase):
    def test_empty_provider_formals_keep_a_real_zero_argument_call(self):
        data = interface()
        data['procedures'][0]['formals'] = []
        text = 'module empty; sum Answer { Err, Ok } triple()->Answer; pub run()->Answer{return triple();}'
        checked = check(text, library(data))
        plan = checked.observation['providers']['triple']
        self.assertEqual(plan['inputs'], [])
        self.assertEqual(plan['formals'], [])
        self.assertEqual(checked.api('run')['functions']['run']['parameters'], [])
        for storage in ('ordinary', 'temporary', 'lazy'):
            options = dict(temporary_outputs=storage != 'ordinary', lazy_locals=storage == 'lazy')
            for calls in ('inline', 'shared'):
                emitted, _ = export(checked, 'run', calls=calls, **options)
                self.assertRegex(emitted, r'call triple +-> \w+ \w+')
        with self.assertRaises(Diagnostic) as caught:
            check(text, library(data, enabled=False))
        self.assertEqual(caught.exception.code, 'S_LIBRARY')

    def refusal(self, text=None, data=None, code='S_LIBRARY'):
        with self.assertRaises(Diagnostic) as caught:
            check(source() if text is None else text, library(data))
        self.assertEqual(caught.exception.code, code, str(caught.exception))

    def test_normal_gate_stays_closed_and_internal_emission_uses_named_exits(self):
        with self.assertRaises(Diagnostic) as caught:
            check(source(), library(enabled=False))
        self.assertEqual(caught.exception.code, 'S_LIBRARY')
        value = check(source(), library())
        plan = value.observation['providers']['triple']
        formals = [f['name'] for f in plan['formals']]
        self.assertEqual([formals[i] for i in plan['inputs']], ['mode', 'n'])
        self.assertEqual(formals, ['n', 'mode', 'a', 'b', 'c'])
        self.assertEqual([formals[i] for i in plan['ok']['outputs']], ['a', 'b', 'c'])
        self.assertEqual(plan['err']['outputs'], [])
        self.assertEqual(value.observation['sums'][value.functions['direct']['result']][0], ['Err', []])
        for strategy in ('inline', 'shared'):
            text, mapping = export(value, 'direct', calls=strategy)
            self.assertEqual(text.count('call triple '), 1)
            self.assertTrue(mapping)

    def test_temporary_outputs_are_all_snapshotted_before_any_drop(self):
        checked = check(source(), library())
        text, _ = export(checked, 'direct', temporary_outputs=True)
        rows = text.splitlines()
        call = next(line for line in rows if line.strip().startswith('call triple '))
        good = call.split(' -> ', 1)[1].split()[0]
        start = rows.index(good + ':') + 1
        first_drop = next(i for i in range(start, len(rows)) if rows[i].strip().startswith('drop '))
        output_slots = call.split(' -> ', 1)[0].split()[-3:]
        snapshots = [parts[2] for line in rows[start:first_drop]
                     if (parts := line.split()) and parts[0] == 'set' and parts[2] in output_slots]
        self.assertEqual(snapshots, output_slots)
        export(checked, 'direct', calls='shared', temporary_outputs=True)

    def test_malformed_declared_shapes_cannot_hide_arity_or_authority(self):
        for change in ('extra', 'missing', 'dead', 'error', 'generic', 'loan', 'bytes', 'owner', 'input'):
            data = interface()
            proc = data['procedures'][0]
            if change == 'extra':
                extra = deepcopy(proc['formals'][-1]); extra['name'] = 'extra'; proc['formals'].append(extra)
            elif change == 'missing':
                proc['formals'].pop()
            elif change == 'dead':
                proc['formals'][-1]['ok'] = False
            elif change == 'error':
                proc['formals'][-1]['err'] = True
            elif change == 'generic':
                proc['params'] = ['T']
            elif change == 'loan':
                proc['formals'][0]['loanFrom'] = 'other'
            elif change in ('bytes', 'owner'):
                proc['formals'][0]['ty'] = {'kind':'bytes'} if change == 'bytes' else {'kind':'nominal','name':'Owner','arguments':[]}
            else:
                proc['formals'][0]['name'] = 'different'
            with self.subTest(change=change):
                self.refusal(data=data)

    def test_public_inferred_and_wrong_constructor_prototypes_refuse(self):
        self.refusal(source().replace('triple(mode:Mode', 'pub triple(mode:Mode', 1))
        self.refusal(source().replace('triple(mode:Mode', 'triple(mode', 1), code='S_SIGNATURE')
        self.refusal(source().replace('sum Triple { Err, Ok', 'sum Triple { Refused, Ok', 1))

    def test_all_zero_to_three_field_shapes_have_exact_word_plans(self):
        def bind(data, yes, no):
            return request('provider-inquiry', path='', action='bind', providerInterface=data,
                           providerOptions=library(data).options, callee='triple',
                           arguments=[[name, {'kind': 'word'}] for name in ('mode', 'n')],
                           successCount=yes, errorCount=no)

        for yes in range(4):
            for no in range(4):
                data = interface()
                data['procedures'][0]['formals'] = data['procedures'][0]['formals'][:2]
                fields = []
                for i in range(max(yes, no)):
                    fields.append(dict(name='field'+str(i), ty=dict(kind='word'), loanFrom=None,
                                       entry=False, ok=i<yes, err=i<no))
                data['procedures'][0]['formals'] += fields
                plan = bind(data, yes, no)
                self.assertEqual(len(plan['ok']['outputs']), yes)
                self.assertEqual(len(plan['err']['outputs']), no)
        for counts in ((4, 0), (0, 4), (-1, 0), (True, 0)):
            with self.subTest(counts=counts), self.assertRaises((Diagnostic, RuntimeError)):
                bind(interface(), *counts)

    def test_opted_in_provider_preserves_legacy_result_bytes_and_api(self):
        data = interface()
        data['procedures'][0]['formals'] = data['procedures'][0]['formals'][:3]
        data['procedures'][0]['formals'][-1]['err'] = True
        text = '''module old; domain N=0..10; domain M=0..1;
triple(mode:M,n:N)->Result[N,N];
pub run(n:N,mode:M)->Result[N,N]{return triple(mode,n);}
'''
        old = check(text, library(data, enabled=False))
        internal = check(text, library(data))
        self.assertEqual(old.api(), internal.api())
        self.assertEqual(export(old, 'run'), export(internal, 'run'))
        self.assertEqual(export(old, 'run', calls='shared'), export(internal, 'run', calls='shared'))

    def test_frozen_values_distinguish_padding_guard_and_case_order(self):
        cases = json.loads((HERE/'cases.json').read_text())['cases']
        self.assertEqual(len(cases), 25)
        wanted = {(c['entry'], tuple(c['inputs'])): c for c in cases}
        self.assertEqual(wanted['direct', (8,1)]['words'], [1,8,9,10])
        self.assertEqual(wanted['direct', (9,0)]['words'], [0,0,0,0])
        self.assertTrue(wanted['ignore', (9,1)]['trap'])


if __name__ == '__main__':
    unittest.main()
