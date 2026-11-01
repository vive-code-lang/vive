"""The isolated experiment must return fully checked ordinary custody nodes."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.failure_scopes import probe, walk
from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.shared import emit_shared
from surface.compiler.ownership import check_ownership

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
    return CoreLibrary(PROVIDER, interface() if data is None else data)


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
                if row['isolated']=='refuse':
                    with self.assertRaises(Diagnostic) as caught:probe(source,library())
                    self.assertEqual(caught.exception.code,row['code'])
                else:
                    checked=probe(source,library())
                    self.assertEqual(checked.failure_scope_report['marked_owners'],2)
                    for text,mapping in (Emitter(checked).program_export('run'),emit_shared(checked,'run')):
                        self.assertIn('call close_choice ',text)
                        self.assertTrue(mapping)

    def test_frozen_positive_and_refusal_neighbors(self):
        for case in json.loads((HERE / 'source-neighbors.json').read_text())['cases']:
            with self.subTest(case=case['id']):
                if case['experimental'] == 'refuse':
                    with self.assertRaises(Diagnostic):
                        probe(candidate(case), library(), source_name='candidate.vive')
                    continue
                checked = probe(candidate(case), library(), source_name='candidate.vive')
                self.assertIsInstance(checked, Checked)
                self.assertTrue(checked.failure_scope_report['ordinary_custody_rechecked'])
                self.assertFalse(checked.failure_scope_report['public_admission'])
                for fn in checked.functions.values():
                    self.assertFalse(any(n.kind == 'failure_scope' for n in walk(fn.body)))
                # Rechecking the typed owner-match nodes must remain effective.
                copy = deepcopy(checked)
                check_ownership(copy)
                for text,mapping in (Emitter(checked).program_export('run'), emit_shared(checked,'run')):
                    self.assertIn('call close_choice ', text)
                    self.assertTrue(mapping)

    def test_owner_identity_survives_a_scalar_shadow_at_explicit_failure(self):
        case = next(c for c in json.loads((HERE/'source-neighbors.json').read_text())['cases']
                    if c['id'] == 'explicit-return-replace')
        source = candidate(case).replace('Err(e) => { return Err(e); }',
            'Err(e) => { first:Code := e; return Err(first); }')
        checked = probe(source, library())
        self.assertEqual(checked.failure_scope_report['marked_owners'], 2)
        self.assertGreater(checked.failure_scope_report['failure_sites'], 0)
        Emitter(checked).program_export('run')

    def test_retaining_refusal_cannot_masquerade_as_both_exit_consumption(self):
        data = interface()
        next(p for p in data['procedures'] if p['name']=='take_choice')['formals'][0]['err']=True
        with self.assertRaises(Diagnostic) as caught:
            probe((HERE/'client.vive.in').read_text(), library(data))
        self.assertEqual(caught.exception.code, 'S_LIBRARY')
        self.assertIn('occupancy', caught.exception.message)

    def test_unmarked_sources_keep_exact_default_api_and_emission(self):
        source = (PROVIDER.parent/'client.vive').read_text()
        ordinary = Checked(source, library())
        through_probe = probe(source, library())
        self.assertEqual(ordinary.api(), through_probe.api())
        self.assertEqual(Emitter(ordinary).program_export('run'),
                         Emitter(through_probe).program_export('run'))
        self.assertEqual(emit_shared(ordinary,'run'), emit_shared(through_probe,'run'))

    def test_private_typed_preparation_is_not_an_emittable_program(self):
        source = (PROVIDER.parent/'client.vive').read_text()
        prepared = object.__new__(Checked)
        prepared._prepare(source, library())
        with self.assertRaisesRegex(ValueError, 'incomplete typed preparation'):
            Emitter(prepared)
        prepared._validate_ownership()
        Emitter(prepared).program_export('run')

    def test_custody_recheck_cannot_skip_an_already_classified_owner_match(self):
        checked = probe((HERE/'client.vive.in').read_text(), library())
        acquired = next(n for n in walk(checked.functions['run'].body) if n.kind=='owner_match')
        successful = next(a for a in acquired.value if a.token.text=='Ok')
        # Remove the whole inner acquisition/consumption tree after classification.
        # A second ordinary custody check must still see the outer live owner.
        from surface.compiler.frontend import Node, Token
        successful.children = [Node('return', Token('return',1,1), children=[
            Node('result', Token('Ok',1,1), value='Ok', children=[])])]
        with self.assertRaises(Diagnostic) as caught:
            check_ownership(checked)
        self.assertEqual(caught.exception.code, 'S_RESOURCE')
