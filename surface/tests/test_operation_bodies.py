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


if __name__ == '__main__':
    unittest.main()
