"""Explicit draft inputs, independent text expectations and real Lean rechecks."""
from copy import deepcopy
from dataclasses import replace
import unittest

from surface.authoring.binding_drafts import PLACEHOLDER, draft_binding, recheck
from surface.tools.native_frontend import Diagnostic

OPTIONS = {'experimentalWordOutcomes': True}
TEMPLATE = '''module binding_example;
domain Input=0..10;
domain Mode=0..1;
domain Code=0..63;
/* BINDING_DRAFT */
pub run(n:Input,mode:Mode)->Result[Input,Code]{return probe(mode,n);}
'''


def interface():
    def formal(name, entry):
        return dict(name=name, ty={'kind': 'word'}, loanFrom=None,
                    entry=entry, ok=True, err=True)
    return dict(nominals=[], procedures=[dict(name='probe', params=[],
        keyParams=[], orderParams=[], formals=[formal('n', True),
            formal('mode', True), formal('out', False)])])


def draft(data=None, **changes):
    fields = dict(target='probe', parameters=[('mode', 'Mode'), ('n', 'Input')],
                  success='Input', error='Code', provider_options=OPTIONS)
    fields.update(changes)
    return draft_binding(interface() if data is None else data, **fields)


class BindingDrafts(unittest.TestCase):
    def test_independent_prototype_and_reordered_actual_formals(self):
        value = draft()
        self.assertEqual(value.prototype, 'probe(mode:Mode,n:Input)->Result[Input,Code];')
        self.assertEqual(value.plan['inputs'], [1, 0])
        self.assertEqual([f['name'] for f in value.plan['formals']], ['n', 'mode', 'out'])
        self.assertEqual(value.plan['ok']['outputs'], [2])
        self.assertEqual(value.plan['err']['outputs'], [2])
        checked = recheck(value, TEMPLATE, interface=interface(), provider_options=OPTIONS)
        self.assertEqual(checked['providers']['probe']['inputs'], [1, 0])
        self.assertIn('run', checked['functions'])

    def test_equal_physical_words_keep_distinct_explicit_source_domains(self):
        value = draft()
        reports = [recheck(value, TEMPLATE.replace('Input=0..10', f'Input=0..{bound}'),
                           interface=interface(), provider_options=OPTIONS)
                   for bound in (3, 255)]
        self.assertEqual(reports[0]['providers'], reports[1]['providers'])
        self.assertNotEqual(reports[0]['domains']['Input'], reports[1]['domains']['Input'])
        self.assertNotEqual(reports[0]['api']['fingerprint'], reports[1]['api']['fingerprint'])

    def test_missing_duplicate_and_invented_formal_names_refuse(self):
        for parameters in ([('n', 'Input')], [('n', 'Input'), ('n', 'Mode')],
                           [('mode', 'Mode'), ('invented', 'Input')]):
            with self.subTest(parameters=parameters), self.assertRaises(RuntimeError):
                draft(parameters=parameters)

    def test_loans_carriers_generic_and_exit_mismatches_refuse(self):
        for mutation in ('loan', 'paired', 'carrier', 'output-carrier', 'err', 'generic'):
            data = interface()
            proc = data['procedures'][0]
            if mutation == 'loan':
                proc['formals'][0]['loanFrom'] = 'root'
            elif mutation == 'paired':
                proc['formals'][0]['pairedFrom'] = ['left', 'right']
            elif mutation == 'carrier':
                proc['formals'][0]['ty'] = {'kind': 'bytes'}
            elif mutation == 'output-carrier':
                proc['formals'][2]['ty'] = {'kind': 'bytes'}
            elif mutation == 'err':
                proc['formals'][2]['err'] = False
            else:
                proc['params'] = ['T']
            with self.subTest(mutation=mutation), self.assertRaises(RuntimeError):
                draft(data)

    def test_nonretained_scalar_is_outside_the_draft_experiment(self):
        data = interface()
        data['procedures'][0]['formals'][0]['ok'] = False
        with self.assertRaisesRegex(ValueError, 'retained scalar'):
            draft(data)

    def test_no_outcome_option_is_implicitly_granted(self):
        with self.assertRaisesRegex(RuntimeError, 'internal provider option'):
            draft(provider_options={})
        with self.assertRaisesRegex(RuntimeError, 'internal provider option'):
            draft(provider_options={'experimentalWordOutcomes': False})

    def test_identifier_and_type_injection_never_becomes_source(self):
        for changes in (
            dict(target='probe; domain Extra=0..1;'),
            dict(parameters=[('mode', 'Mode'), ('n', 'Input /* hidden */')]),
            dict(parameters=[('mode', 'Mode'), ('n:Input,extra', 'Input')]),
            dict(success='Input,Code]; other()->Result[Input'),
            dict(error='Code; domain Extra=0..1;'),
        ):
            with self.subTest(changes=changes), self.assertRaises((Diagnostic, RuntimeError, ValueError)):
                draft(**changes)

    def test_deliberately_edited_text_is_rechecked_and_the_saved_plan_is_no_grant(self):
        value = draft()
        edited = replace(value, prototype=value.prototype.replace('n:Input', 'n:Missing'))
        with self.assertRaises(Diagnostic):
            recheck(edited, TEMPLATE, interface=interface(), provider_options=OPTIONS)
        stale = deepcopy(interface())
        stale['procedures'][0]['formals'][2]['err'] = False
        with self.assertRaises(Diagnostic):
            recheck(value, TEMPLATE, interface=stale, provider_options=OPTIONS)

    def test_placeholder_is_exact_and_unresolved_types_need_a_real_recheck(self):
        value = draft(success='Unresolved')
        for template in (TEMPLATE.replace(PLACEHOLDER, ''), TEMPLATE + PLACEHOLDER):
            with self.assertRaises(ValueError):
                value.source(template)
        with self.assertRaises(Diagnostic):
            recheck(value, TEMPLATE, interface=interface(), provider_options=OPTIONS)


if __name__ == '__main__':
    unittest.main()
