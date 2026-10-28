"""Frozen source probe cases remain separate from public Surface admission."""
import json
from copy import deepcopy
from pathlib import Path
import unittest

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Diagnostic
from surface.compiler.operation_bodies import probe
from surface.compiler.operation_branches import derive, emit_private
from surface.compiler.operation_calls import project
from surface.compiler.operation_literals import specialize
from surface.tests.operations.split.evidence import validate

ROOT = Path(__file__).resolve().parents[2]
HERE = ROOT/'surface/tests/operations/composition'


class OperationBodies(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.corpus = json.loads((HERE/'body-source.json').read_text())
        cls.base = (HERE/cls.corpus['base']).read_text()
        record = json.loads((ROOT/'docs/spec/results/surface-operation-branch-plan.json').read_text())
        query = json.loads(next(c for c in record['commands'] if c['label'] == 'provider-query')['stdout'])
        cls.library = CoreLibrary(ROOT/'core/bench/resource/owned-read/protocol.vive', query)

    def test_five_positive_sources_and_complete_context(self):
        original = json.loads((HERE/'plan-cases.json').read_text())['positive']
        expected = emit_private(derive(specialize(project(self.library, 'target_first'), {'value': 0}),
                                       original['arms']), 'finish')
        for case in self.corpus['positive']:
            with self.subTest(case=case['id']):
                body = probe(case['source'], self.library, source_name='client.vive')
                text, locations = body.emit()
                context = body.contract()
                self.assertTrue(context['experimental'])
                self.assertFalse(context['public'])
                self.assertEqual([f['name'] for f in context['roles'] if f['err']], context['ordinary_exits']['err'])
                if case['plan'] == 'existing explicit branch positive':
                    self.assertEqual(text.split('\n', 3)[3], expected)
                    self.assertEqual(context['ordinary_exits'], {'ok': ['slot', 'observed', 'late'], 'err': ['slot', 'both']})
                    self.assertEqual(next(f for f in context['roles'] if f['name'] == 'observed')['core_type'], 'word')
                elif case['id'] == 'extra-refusal-word':
                    self.assertEqual(context['ordinary_exits'], {'ok': ['slot', 'data', 'late'], 'err': ['slot', 'both', 'hint']})
                else:
                    self.assertEqual(context['ordinary_exits'], {'ok': ['slot', 'data', 'late'], 'err': ['slot', 'both']})
                self.assertEqual({r['core_line'] for r in locations}, set(range(4, len(text.splitlines())+1)))
                self.assertTrue(all(r['source'] == 'client.vive' for r in locations))

    def test_twenty_six_source_located_refusals(self):
        for case in self.corpus['negative']:
            self.assertEqual(self.base.count(case['old']), 1)
            source = self.base.replace(case['old'], case['new'])
            with self.subTest(case=case['id']), self.assertRaises(Diagnostic) as caught:
                probe(source, self.library, source_name='client.vive')
            self.assertEqual((caught.exception.code, caught.exception.token.line, caught.exception.token.source),
                             (case['code'], case['line'], 'client.vive'), case['id'])

    def test_explicit_actions_and_identity_forwarding_have_distinct_origins(self):
        body = probe(self.base, self.library, source_name='client.vive')
        text, mappings = body.emit(); lines = text.splitlines()
        by_line = {r['core_line']: r['line'] for r in mappings}
        self.assertEqual(by_line[next(i+1 for i, s in enumerate(lines) if s.startswith('  buffer.exchange'))], 5)
        self.assertEqual(by_line[next(i+1 for i, s in enumerate(lines) if s == '  return ok')], 7)
        self.assertEqual(by_line[next(i+1 for i, s in enumerate(lines) if s == '  return err')], 2)
        self.assertEqual(body.contract()['identity_forwarded_exits'], ['err'])

    def test_retained_probe_evidence_preserves_context_and_source_limits(self):
        record = json.loads((ROOT/'docs/spec/results/surface-operation-body-probe.json').read_text())
        validate(record, body_probe=True)
        for mutation in ('lost-duty', 'raw-domain', 'wrong-location', 'public-claim'):
            changed = deepcopy(record)
            fields = changed['derived_contracts']['baseline']['roles']
            if mutation == 'lost-duty': next(f for f in fields if f['name'] == 'late')['ok'] = False
            elif mutation == 'raw-domain': next(f for f in fields if f['name'] == 'observed')['core_type'] = 'Small'
            elif mutation == 'wrong-location': changed['body_sources']['negative'][0]['diagnostic']['line'] += 1
            else: changed['source_kind'] = 'generated Surface private operation forwarding'
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                validate(changed, body_probe=True)

    def test_direct_continuations_preserve_all_explicit_plans(self):
        corpus = json.loads((HERE/'continuation-source.json').read_text())
        controls = {case['id']: case for case in self.corpus['positive']}
        for case in corpus['positive']:
            with self.subTest(case=case['id']):
                body = probe(case['source'], self.library, syntax='continuation')
                control = probe(controls[case['id']]['source'], self.library)
                # Separate parses intentionally allocate distinct lexical views.
                # Compare complete contracts/actions without merging slot identity.
                self.assertEqual(body.plan.specialized, control.plan.specialized)
                self.assertEqual(body.plan.boundary, control.plan.boundary)
                self.assertEqual(body.plan.arms, control.plan.arms)
                self.assertIsNot(body.plan.slots[0], control.plan.slots[0])
                for plan in (body.plan, control.plan):
                    root = next(s for s in plan.slots if s.name == plan.boundary.root)
                    self.assertTrue(all(s.anchor is root for s in plan.slots if s.anchor is not None))
                self.assertEqual(body.emit()[0], control.emit()[0])
                context = body.contract(); expected = control.contract()
                self.assertEqual(context.pop('source_form'), 'continuation')
                expected.pop('source_form')
                self.assertEqual(context, expected)

    def test_continuation_refusals_keep_their_frozen_locations(self):
        corpus = json.loads((HERE/'continuation-source.json').read_text())
        base = (HERE/corpus['base']).read_text()
        for case in corpus['negative']:
            self.assertEqual(base.count(case['old']), 1)
            with self.subTest(case=case['id']), self.assertRaises(Diagnostic) as caught:
                probe(base.replace(case['old'], case['new']), self.library,
                      syntax='continuation', source_name='client.vive')
            self.assertEqual((caught.exception.code, caught.exception.token.line), (case['code'], case['line']))

    def test_written_empty_continuation_is_not_identity_forwarding(self):
        for suffix in ('{}', 'else {}', '{} else { return (both); }'):
            with self.subTest(suffix=suffix), self.assertRaises(Diagnostic) as caught:
                probe('module completion; finish = core.target_first(value:0) '+suffix,
                      self.library, syntax='continuation')
            self.assertEqual(caught.exception.code, 'S_BODY_PLAN')

    def test_retained_continuation_receiver_requires_its_own_source_profile(self):
        record = json.loads((ROOT/'docs/spec/results/surface-operation-continuation-probe.json').read_text())
        validate(record, body_probe=True, continuation=True)
        with self.assertRaises(AssertionError): validate(record, body_probe=True)
        changed = deepcopy(record)
        changed['source_maps']['baseline'][0]['source'] = 'unrelated.vive'
        with self.assertRaises(AssertionError): validate(changed, body_probe=True, continuation=True)

    def test_frame_budget_counts_hidden_and_branch_local_slots(self):
        def source(count):
            words = ['n'+str(i) for i in range(count)]
            return ('module completion; finish = core.target_first(value:0) { '+
                    ' '.join(name+' := 0;' for name in words)+
                    ' drop(data); return ('+', '.join(words+['late'])+'); }')
        # Six provider slots, including the hidden literal and consumed backing.
        accepted = probe(source(250), self.library, syntax='continuation')
        self.assertEqual(len(accepted.plan.boundary.roles('ok')), 252)
        with self.assertRaises(Diagnostic) as caught:
            probe(source(251), self.library, syntax='continuation')
        self.assertEqual(caught.exception.code, 'S_LIMIT')
        self.assertIn('hidden operands', caught.exception.message)


if __name__ == '__main__':
    unittest.main()
