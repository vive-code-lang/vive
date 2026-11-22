"""The isolated profile checks marked ownership and preserves source behavior."""
import json
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, Provider, check, export, load, request

HERE = Path(__file__).resolve().parents[1] / 'resources/failure-scope'
PROVIDER = HERE.parent / 'stored-choice/lossless/provider.vive'


def interface():
    word = {'kind': 'word'}
    owner = {'kind':'nominal', 'name':'HeldChoice', 'arguments':[]}
    def f(name, ty, bits):
        return dict(name=name, ty=ty, loanFrom=None, **dict(zip(('entry','ok','err'),bits)))
    def p(name, formals):
        return dict(name=name, params=[], keyParams=[], orderParams=[], formals=formals)
    return dict(nominals=[dict(name='HeldChoice', params=[], resource=True,
        hostOwned=False, constructible=False, fields=[], anchor=None)], procedures=[
        p('make_choice', [f(n,word,(True,True,True)) for n in ('arm','tag','cleanup')] +
          [f('owner',owner,(False,True,False)), f('code',word,(False,False,True))]),
        p('take_choice', [f('owner',owner,(True,False,False)),
          f('value',word,(False,True,False)), f('code',word,(False,False,True))]),
        p('close_choice', [f('owner',owner,(True,False,False)),
          f('done',word,(False,True,False)), f('code',word,(False,False,True))]),
        p('fail_work', [f('code',word,(True,True,True)), f('result',word,(False,True,True))]),
    ])


def library(data=None):
    return Provider(PROVIDER, interface() if data is None else data)


def probe(source, provider, *, source_name='<source>', **features):
    return load(source_name, provider, source=source, source_profile='control',
                experimental_failure_scopes=True, isolated_failure_scopes=True, **features)


def exports(program, entry):
    return tuple(export(program, entry, calls=mode) for mode in ('inline', 'shared'))


def candidate(case):
    source = (HERE / 'client.vive.in').read_text()
    for old,new in case['edits']:
        assert old in source
        source = source.replace(old,new)
    return source


class FailureScopeExperiment(unittest.TestCase):
    def test_admission_runtime_suite_keeps_independent_policy_histories(self):
        import importlib
        runner = importlib.import_module('surface.tests.resources.failure-scope.check')
        policies, forms = runner.admission_corpus()
        self.assertEqual({key:len(rows) for key,rows in policies.items()}, {'replace':35,'keep':14})
        admitted = {name:row['policy'] for name,row in forms.items() if row['admission']=='admit'}
        self.assertEqual(admitted, {'contextual-policy-identifiers':'replace',
                                  'scalar-shadow-replace':'replace','scalar-shadow-keep':'keep'})
        self.assertEqual(runner.profile_contract('admission-neighbors')['reference'],217)

    def test_additional_admission_neighbors_preserve_profile_and_binding_identity(self):
        bases = {row['id']: row for row in json.loads((HERE/'source-neighbors.json').read_text())['cases']}
        for row in json.loads((HERE/'admission-cases.json').read_text())['cases']:
            source = candidate(bases[row['base']])
            for old,new in row['edits']:
                self.assertIn(old,source)
                source = source.replace(old,new)
            with self.subTest(case=row['id']):
                if row['isolated']=='refuse' and row['id'] != 'pure-loop-before-markers':
                    with self.assertRaises(Diagnostic) as caught:probe(source,library())
                    self.assertEqual(caught.exception.code,row['code'])
                else:
                    checked=probe(source,library())
                    self.assertEqual(checked.observation['failure_scope_report']['marked_owners'],2)
                    for text,mapping in exports(checked, 'run'):
                        self.assertIn('call close_choice ',text)
                        self.assertTrue(mapping)

    def test_frozen_positive_and_refusal_neighbors(self):
        for case in json.loads((HERE / 'source-neighbors.json').read_text())['cases']:
            with self.subTest(case=case['id']):
                if case['experimental'] == 'refuse' and case['id'] not in {'mixed-policies', 'expression-nested-propagation'}:
                    with self.assertRaises(Diagnostic):
                        probe(candidate(case), library(), source_name='candidate.vive')
                    continue
                checked = probe(candidate(case), library(), source_name='candidate.vive')
                report = checked.observation['failure_scope_report']
                self.assertTrue(report['ownership_checked'])
                self.assertFalse(report['public_admission'])
                for text,mapping in exports(checked, 'run'):
                    self.assertIn('call close_choice ', text)
                    self.assertTrue(mapping)

    def test_owner_identity_survives_a_scalar_shadow_at_explicit_failure(self):
        case = next(c for c in json.loads((HERE/'source-neighbors.json').read_text())['cases']
                    if c['id'] == 'explicit-return-replace')
        source = candidate(case).replace('Err(e) => { return Err(e); }',
            'Err(e) => { first:Code := e; return Err(first); }')
        checked = probe(source, library())
        self.assertEqual(checked.observation['failure_scope_report']['marked_owners'], 2)
        def position(snippet, token):
            return next((i, line.index(snippet) + snippet.index(token) + 1)
                        for i, line in enumerate(source.splitlines(), 1) if snippet in line)
        line, _ = position('return Err(first)', 'return')
        exits = [row for row in checked.observation['failure_scope_report']['failures']
                 if row['line'] == line]
        self.assertEqual(len(exits), 1)
        observed = [(duty['name'], (duty['line'], duty['column']), duty['policy'])
                    for duty in exits[0]['cleanup']]
        self.assertEqual(observed, [(name, position('using replace '+name, name), 'replace')
                                    for name in ('second', 'first')])
        export(checked, 'run')

    def test_retaining_refusal_cannot_masquerade_as_both_exit_consumption(self):
        data = interface()
        next(p for p in data['procedures'] if p['name']=='take_choice')['formals'][0]['err']=True
        with self.assertRaises(Diagnostic) as caught:
            probe((HERE/'client.vive.in').read_text(), library(data))
        self.assertEqual(caught.exception.code, 'S_LIBRARY')
        self.assertIn('take_choice', caught.exception.message)

    def test_unmarked_sources_keep_exact_default_api_and_emission(self):
        source = (PROVIDER.parent/'client.vive').read_text()
        ordinary = check(source, library())
        through_probe = probe(source, library())
        self.assertEqual(ordinary.api(), through_probe.api())
        self.assertEqual(exports(ordinary, 'run'), exports(through_probe, 'run'))

    def test_emit_cannot_bypass_custody_for_a_successful_return(self):
        program = probe((HERE / 'client.vive.in').read_text(), library())
        # Leave the outer marked owner live on a successful return.
        broken = program.fields['source'].replace('left := take_choice(first)?;', 'left := 0;')
        for operation in ('inspect', 'emit-core-export'):
            with self.subTest(operation=operation), self.assertRaises(Diagnostic) as caught:
                request(operation, **dict(program.fields, source=broken), entry='run')
            self.assertEqual(caught.exception.code, 'S_RESOURCE')
