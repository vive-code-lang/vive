"""Byte source qualification retains every subject, guard and actual receiver."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

evidence=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.source_evidence')
REPORT=Path(__file__).resolve().parents[2]/'docs/research/results/borrowed-byte-calls/surface-qualification.json'


class ByteSourceEvidence(unittest.TestCase):
    def test_complete_original_tape_and_guarded_source_runtime_receipts(self):
        evidence.validate(json.loads(REPORT.read_text()))

    def test_archive_reconstructs_all_source_api_maps_commands_and_observations(self):
        data=evidence.expand(json.loads(REPORT.read_text()))
        self.assertEqual(len(data['surface']),30)
        self.assertEqual(len(data['commands']),736)
        self.assertEqual(len(data['runs']),552)
        self.assertEqual(evidence.expand(evidence.archive(data)),data)

    def test_missing_or_forged_bounds_memory_access_publication_and_execution_refuse(self):
        raw=evidence.expand(json.loads(REPORT.read_text()))
        for defect in ('run','command','duplicate','normal','source','api','query','memory','output','flags','timeout','grant'):
            data=deepcopy(raw);commands={c['label']:c for c in data['commands']}
            if defect=='run':data['runs'].pop()
            elif defect=='command':data['commands'].pop()
            elif defect=='duplicate':data['surface'].append(deepcopy(data['surface'][0]))
            elif defect=='normal':data['normal_admission']=True
            elif defect=='source':data['surface'][0]['source']+='\n// changed\n'
            elif defect=='api':data['surface'][0]['api']['functions']['header']['access']['input']='edit'
            elif defect=='query':
                row=commands['declarations'];q=json.loads(row['stdout'])
                next(p for p in q['procedures'] if p['name']=='av1_sized_obu_header')['formals'][0]['loanFromAny']=['other']
                row['stdout']=json.dumps(q)
            elif defect=='memory':
                row=commands['ordinary-inline-header-reference'];r=json.loads(row['stdout']);r['unchanged_memory']-=1;row['stdout']=json.dumps(r)
            elif defect=='output':commands['ordinary-inline-window-O2-right-offset-header-only']['stdout']='{"ok":true,"words":[1,3,5,1]}'
            elif defect=='flags':commands['ordinary-inline-window-sanitized-build']['argv'].remove('-fno-sanitize-recover=all')
            elif defect=='timeout':commands['ordinary-inline-header-reference']['outcome']='timeout'
            else:commands['ordinary-inline-header-export']['argv']+=['--trust-foreign-module','anything']
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                evidence.validate(data)

    def test_host_alias_refusals_and_catchable_empty_input_error_stay_distinct(self):
        data=json.loads(REPORT.with_name('host-publication.json').read_text())
        evidence.validate_aliases(data)
        for defect in ('missing','c','controls','run','flags'):
            changed=deepcopy(data)
            if defect=='missing':changed['commands'].pop()
            elif defect=='c':next(c for c in changed['commands'] if c['label'].endswith('-export'))['exact_qualified_c']=False
            elif defect=='controls':changed['controls'].pop()
            elif defect=='run':changed['runs'][0]['controls']=6
            else:next(c for c in changed['commands'] if c['label'].endswith('-sanitized-build'))['argv'].remove('-fno-sanitize-recover=all')
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                evidence.validate_aliases(changed)

    def test_fresh_core_and_byte_hooks_preserve_all_word_and_byte_clients(self):
        data=json.loads(REPORT.with_name('issued-reconciliation.json').read_text())
        evidence.validate_reconciliation(data)
        for defect in ('missing','core','c','query','runtime'):
            changed=deepcopy(data)
            if defect=='missing':changed['commands'].pop()
            elif defect=='core':next(c for c in changed['commands'] if c['label'].endswith('-emit'))['exact_qualified_core']=False
            elif defect=='c':next(c for c in changed['commands'] if c['label'].endswith('-export'))['exact_qualified_c']=False
            elif defect=='query':changed['commands'][0]['stdout']='{}'
            else:changed['runtime_reexecuted']=True
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                evidence.validate_reconciliation(changed)

    def test_c79_scalar_output_omission_preserves_explicit_source_guards(self):
        archived=json.loads(REPORT.with_name('c79-reconciliation.json').read_text())
        data=evidence.expand_reconciliation(archived)
        evidence.validate_reconciliation(data)
        self.assertEqual(data['core_tools_built_from'][:8],'b9f2fff1')
        traversal=json.loads(REPORT.with_name('traversal-reconciliation.json').read_text())
        evidence.validate_reconciliation(traversal)
        self.assertEqual(evidence.expand_reconciliation(traversal)['core_tools_built_from'][:8],'497d8008')
        optimizer=json.loads(REPORT.with_name('optimizer-reconciliation.json').read_text())
        evidence.validate_reconciliation(optimizer)
        self.assertEqual(evidence.expand_reconciliation(optimizer)['core_tools_built_from'][:8],'0a7cc588')
        staged=json.loads(REPORT.with_name('c80-reconciliation.json').read_text())
        evidence.validate_reconciliation(staged)
        self.assertEqual(evidence.expand_reconciliation(staged)['core_tools_built_from'][:8],'dc155782')
        scalar=json.loads(REPORT.with_name('scalar-call-reconciliation.json').read_text())
        evidence.validate_reconciliation(scalar)
        self.assertEqual(evidence.expand_reconciliation(scalar)['core_tools_built_from'][:8],'85e454af')
        composition=json.loads(REPORT.with_name('composition-reconciliation.json').read_text())
        evidence.validate_reconciliation(composition)
        self.assertEqual(evidence.expand_reconciliation(composition)['core_tools_built_from'][:8],'7d2c2708')
        for defect in ('base','commands'):
            changed=deepcopy(archived)
            if defect=='base':changed['base']='../anything.json'
            else:changed['changes']['commands']=[]
            with self.subTest(defect=defect),self.assertRaises(AssertionError):
                evidence.expand_reconciliation(changed)


if __name__=='__main__':unittest.main()
