"""Public operation admission cannot borrow an internal probe's qualification."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.operations.body_evidence import validate_source
from surface.tests.operations.split.evidence import validate

ROOT = Path(__file__).resolve().parents[2]


class PublicBodyEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source=json.loads((ROOT/'docs/spec/results/surface-operation-body-source.json').read_text())
        cls.runtime=json.loads((ROOT/'docs/spec/results/surface-operation-body-runtime.json').read_text())

    def test_actual_public_receipts_and_matched_source_pin(self):
        validate_source(self.source); validate(self.runtime,body_surface=True)
        self.assertEqual(self.source['source_revision'],self.runtime['source_revision'])
        with self.assertRaises(AssertionError): validate(self.runtime,body_probe=True,continuation=True)
        replay=json.loads((ROOT/'docs/spec/results/surface-operation-body-reconciled.json').read_text())
        self.assertEqual(replay['format'],'operation-body-identical-receipts')
        self.assertEqual(replay['base_record'],'surface-operation-body-runtime.json')
        self.assertRegex(replay['source_and_tools'],r'^[0-9a-f]{40}$')
        expanded=deepcopy(self.runtime)
        expanded.update(source_revision=replay['source_and_tools'],core_tools_built_from=replay['source_and_tools'])
        validate(expanded,body_surface=True)

    def test_consistently_wrong_context_is_not_an_acceptable_oracle(self):
        for mutation in ('lost-duty','wrong-anchor','hidden-body'):
            changed=deepcopy(self.source)
            contract=changed['positive'][0]['contract']
            if mutation=='lost-duty': contract['ordinary_exits']['ok'].remove('late')
            elif mutation=='wrong-anchor': next(f for f in contract['roles'] if f['name']=='late')['anchor']='other'
            else: contract['body']='static private Core forwarding'
            for row in changed['commands']:
                if row['label'].startswith('identity-refusal-context-'):
                    reply=json.loads(row['stdout'])
                    reply.get('functions',reply.get('operation_contracts'))['finish']=contract
                    row['stdout']=json.dumps(reply)
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError): validate_source(changed)

    def test_probe_substitution_and_missing_refusal_observations_reject(self):
        for mutation in ('internal-probe','lost-allocation-refusal','dirty-source'):
            changed=deepcopy(self.runtime)
            if mutation=='internal-probe':
                next(c for c in changed['commands'] if c['label']=='baseline-surface')['argv'][0]='internal-probe'
            elif mutation=='lost-allocation-refusal':
                changed['observations']['baseline-clang_O2'].pop()
            else: changed['working_changes']=[' M surface/compiler/frontend.py']
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError): validate(changed,body_surface=True)


if __name__=='__main__': unittest.main()
