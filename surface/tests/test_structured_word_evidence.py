"""Structured-call evidence must retain every receiver and actual command."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

evidence = importlib.import_module('surface.tests.libraries.multi-output.evidence')
REPORT = Path(__file__).resolve().parents[2] / 'docs/research/results/structured-word-calls/qualification.json'


class StructuredWordEvidence(unittest.TestCase):
    def test_complete_independent_reference_and_native_receipts(self):
        evidence.validate(json.loads(REPORT.read_text()))

    def test_lossless_archive_retains_all_command_and_source_fields(self):
        archived = json.loads(REPORT.read_text())
        raw = evidence.expand(archived)
        self.assertEqual(len(raw['commands']), 742)
        self.assertEqual(len(raw['surface']), 36)
        self.assertEqual(len(raw['runs']), 148)
        self.assertEqual(evidence.expand(evidence.archive(raw)), raw)

    def test_missing_or_forged_receiver_source_authority_and_sanitizer_receipts_refuse(self):
        raw = evidence.expand(json.loads(REPORT.read_text()))
        for defect in ('run', 'command', 'duplicate', 'word', 'literal', 'timeout',
                       'flags', 'check', 'grant', 'declarations', 'source', 'public', 'mapping', 'counts'):
            data = deepcopy(raw)
            commands = {c['label']:c for c in data['commands']}
            if defect == 'run':
                data['runs'].pop()
            elif defect == 'command':
                data['commands'].pop()
            elif defect == 'duplicate':
                data['runs'].append(deepcopy(data['runs'][0]))
            elif defect == 'word':
                commands['ordinary-inline-direct-O2-4']['stdout'] = '{"inputs":[8,1],"ok":true,"words":[1,8,10,9],"fault":null}'
            elif defect == 'literal':
                data['runs'][0]['cases'][0]['words'][0] = 1
            elif defect == 'timeout':
                commands['ordinary-inline-direct-reference']['outcome'] = 'timeout'
            elif defect == 'flags':
                commands['ordinary-inline-direct-sanitized-build']['argv'].remove('-fno-sanitize-recover=all')
            elif defect == 'check':
                commands['ordinary-inline-direct-check']['argv'][0] = 'pretend-checker'
            elif defect == 'grant':
                commands['ordinary-inline-direct-export']['argv'] += ['--trust-foreign-module','anything']
            elif defect == 'declarations':
                row = commands['declarations']
                interface = json.loads(row['stdout'])
                interface['procedures'][0]['formals'][-1]['err'] = True
                row['stdout'] = json.dumps(interface)
            elif defect == 'source':
                data['surface'][0]['source'] += '\n# different source\n'
            elif defect == 'public':
                data['surface'][0]['public_admission'] = True
            elif defect == 'mapping':
                data['surface'][0]['mappings'][0]['line'] = 999999
            else:
                data['native_observations'] -= 1
            with self.subTest(defect=defect), self.assertRaises((AssertionError,KeyError)):
                evidence.validate(data)

    def test_admitted_semantic_mutants_fail_the_original_oracle(self):
        data = json.loads(REPORT.with_name('admitted-mutations.json').read_text())
        evidence.validate_mutations(data)
        raw = evidence.expand(data)
        self.assertEqual(evidence.expand(evidence.archive(raw)), raw)
        self.assertEqual(len(raw['programs']), 24)
        self.assertEqual(len(raw['runs']), 96)

    def test_mutation_evidence_cannot_claim_detection_without_the_wrong_execution(self):
        raw = evidence.expand(json.loads(REPORT.with_name('admitted-mutations.json').read_text()))
        for defect in ('missing','admission','detected','oracle','trap','mutation','sanitizer','public'):
            data=deepcopy(raw)
            commands={c['label']:c for c in data['commands']}
            if defect=='missing':
                data['runs'].pop()
            elif defect=='admission':
                next(c for c in data['commands'] if c['label'].endswith('-check'))['exit_code']=1
            elif defect=='detected':
                data['runs'][0]['detected']=False
            elif defect=='oracle':
                data['runs'][0]['intended']['words'][1]=999
            elif defect=='trap':
                data['runs'][0]['observed']=dict(inputs=[8,1],ok=False,words=[],fault=None)
            elif defect=='mutation':
                data['programs'][0]['mutated_core']=data['programs'][0]['ordinary_core']
            elif defect=='sanitizer':
                next(c for c in data['commands'] if c['label'].endswith('-sanitized-build'))['argv'].remove('-fno-sanitize-recover=all')
            else:
                data['public_admission']=True
            with self.subTest(defect=defect), self.assertRaises((AssertionError,KeyError)):
                evidence.validate_mutations(data)

    def test_fresh_core_reconciliation_keeps_old_runtime_pins(self):
        data=json.loads(REPORT.with_name('core-reconciliation.json').read_text())
        evidence.validate_reconciliation(data)
        for defect in ('missing','c','declaration','runtime'):
            changed=deepcopy(data)
            if defect=='missing':
                changed['commands'].pop()
            elif defect=='c':
                next(c for c in changed['commands'] if c['label'].endswith('-export'))['exact_original_c']=False
            elif defect=='declaration':
                next(c for c in changed['commands'] if c['label'].endswith('-declarations'))['stdout']='{}'
            else:
                changed['runtime_reexecuted']=True
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                evidence.validate_reconciliation(changed)


if __name__ == '__main__':
    unittest.main()
