"""Refuse incomplete module-scope histories, hidden bodies and weak sanitizers."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

ROOT=Path(__file__).resolve().parents[2]
evidence=importlib.import_module('surface.tests.resources.failure-scope.modules.evidence')


class ModuleScopeEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data=json.loads((ROOT/'docs/research/results/module-failure-scopes/qualification.json').read_text())

    def test_lossless_record_preserves_every_independent_history(self):
        evidence.validate(self.data)
        self.assertEqual(evidence.archive(evidence.expand(self.data)),self.data)

    def test_missing_work_hidden_source_and_weakened_checks_refuse(self):
        for mutation in ('run','case','event','sanitizer','public','source','unchecked','count'):
            data=evidence.expand(self.data)
            if mutation=='run':data['runs'].pop()
            elif mutation=='case':data['runs'][0]['cases'].pop()
            elif mutation=='event':data['runs'][0]['observations'][0]['events']=[]
            elif mutation=='sanitizer':
                row=next(r for r in data['commands'] if r['label'].endswith('-sanitized-build'))
                row['argv'].remove('-fno-sanitize-recover=all')
            elif mutation=='public':data['public_admission']=True
            elif mutation=='source':data['surface'][0]['source_files'].pop('mirror.vive')
            elif mutation=='unchecked':data['surface'][0]['report']['ordinary_custody_rechecked']=False
            else:data['native_observations']-=1
            with self.subTest(mutation=mutation),self.assertRaises((AssertionError,IndexError)):
                evidence.validate(data)

    def test_admitted_wrong_policies_are_detected_by_independent_behavior(self):
        data=json.loads((ROOT/'docs/research/results/module-failure-scopes/wrong-policies.json').read_text())
        evidence.validate_controls(data)
        for mutation in ('missing','same','hidden-error','weakened-sanitizer'):
            changed=deepcopy(data)
            if mutation=='missing':changed['runs'].pop()
            elif mutation=='same':changed['runs'][0]['authored']=changed['runs'][0]['intended']
            elif mutation=='hidden-error':changed['runs'][0]['intended_observations']=changed['runs'][0]['observations']
            else:
                row=next(c for c in changed['commands'] if c['label'].endswith('-sanitized-build'))
                row['argv'].remove('-fno-sanitize-recover=all')
            with self.subTest(mutation=mutation),self.assertRaises(AssertionError):evidence.validate_controls(changed)

    def test_normal_history_requires_actual_normal_cli_emission(self):
        data=json.loads((ROOT/'docs/research/results/module-failure-scopes/normal-qualification.json').read_text())
        evidence.validate(data,normal=True)
        self.assertEqual(evidence.archive(evidence.expand(data),normal=True),data)
        changed=evidence.expand(data)
        changed['commands']=[c for c in changed['commands'] if not c['label'].endswith('-normal-emit')]
        with self.assertRaises(KeyError):evidence.validate(changed,normal=True)
        with self.assertRaises(AssertionError):evidence.validate(self.data,normal=True)

    def test_normal_policy_controls_require_real_cli_emission(self):
        data=json.loads((ROOT/'docs/research/results/module-failure-scopes/normal-wrong-policies.json').read_text())
        evidence.validate_controls(data,normal=True)
        changed=deepcopy(data)
        changed['commands']=[c for c in changed['commands'] if not c['label'].endswith('-normal-emit')]
        with self.assertRaises(KeyError):evidence.validate_controls(changed,normal=True)

    def test_independent_peer_relay_keeps_source_and_physical_observations(self):
        data=json.loads((ROOT/'docs/research/results/module-failure-scopes/peer-relay.json').read_text())
        evidence.validate_peer(data)
        for mutation in ('refusal','scope','history','sanitizer'):
            changed=deepcopy(data)
            if mutation=='refusal':changed['source_checks'].pop(0)
            elif mutation=='scope':changed['source_checks'][-1]['scope']['public_admission']=False
            elif mutation=='history':changed['observations']['gcc']=''
            else:changed['commands'][5]['argv'].remove('-fsanitize=address,undefined')
            with self.subTest(mutation=mutation),self.assertRaises(AssertionError):evidence.validate_peer(changed)

    def test_actual_root_edit_has_independent_before_and_after_behavior(self):
        data=json.loads((ROOT/'docs/research/results/module-failure-scopes/normal-edit-runtime.json').read_text())
        evidence.validate_edit_runtime(data)
        for mutation in ('run','before','after','edit','admission','sanitizer'):
            changed=deepcopy(data)
            if mutation=='run':changed['runs'].pop()
            elif mutation in ('before','after'):
                row=next(r for r in changed['runs'] if r['receiver']=='native' and r['stage']==mutation)
                row['observations'][0]['events']=['unexpected acquisition']
            elif mutation=='edit':changed['edits'].pop()
            elif mutation=='admission':changed['edits'][0]['application']['core_admission']='passed'
            else:
                row=next(c for c in changed['commands'] if c['label'].endswith('-sanitized-build'))
                row['argv'].remove('-fno-sanitize-recover=all')
            with self.subTest(mutation=mutation),self.assertRaises(AssertionError):evidence.validate_edit_runtime(changed)


if __name__=='__main__':unittest.main()
