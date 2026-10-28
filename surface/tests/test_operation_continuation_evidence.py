"""Forced ordinary exits must retain every independent observation."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.operations.settlement.nested.continuations import validate
from surface.tests.operations.split.evidence import validate as validate_body

ROOT=Path(__file__).resolve().parents[2]
RESULTS=ROOT/'docs/spec/results'


class OperationContinuationEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record=json.loads((RESULTS/'surface-nested-operation-refusals.json').read_text())

    def test_complete_forced_exits_and_actual_public_body_replay(self):
        self.assertEqual(validate(self.record),dict(reference=60,native=360,mutant_reference=14,mutant_native=14))
        replay=json.loads((RESULTS/'surface-body-d55-reconciliation.json').read_text())
        self.assertEqual(set(replay['replace_top_level']),{'source_revision','core_tools_built_from'})
        original=json.loads((RESULTS/replay['base_report']).read_text())
        validate_body({**original,**replay['replace_top_level']},body_surface=True)

    def test_missing_refusal_denial_or_leak_check_is_rejected(self):
        for mutation in ('missing-refusal','missing-denial','disabled-leaks','false-source','dirty-source'):
            record=deepcopy(self.record)
            if mutation=='missing-refusal':
                record['commands']=[c for c in record['commands'] if c['label']!='observer-refuses-internal-plan-reference']
            elif mutation=='missing-denial':
                record['commands']=[c for c in record['commands'] if c['label']!='close-refuses-hand-Core-sanitized-zero-fresh-1']
            elif mutation=='disabled-leaks':record['environment']['ASAN_OPTIONS']='detect_leaks=0'
            elif mutation=='false-source':record['scope']='public Surface nested calls'
            else:record['working_changes']=[' M provider.vive']
            with self.subTest(mutation=mutation),self.assertRaises((AssertionError,KeyError)):
                validate(record)

    def test_wrong_refusal_only_values_are_not_accepted(self):
        for label,words in (
            ('close-refuses-hand-Core-clang_O2-seven-stale-0',[1,0]),
            ('observer-refuses-internal-plan-clang_O2-seven-stale-0',[1,1,0])):
            record=deepcopy(self.record)
            row=next(c for c in record['commands'] if c['label']==label)
            observed=json.loads(row['stdout']);observed['words']=words;row['stdout']=json.dumps(observed)
            with self.subTest(label=label),self.assertRaises(AssertionError):validate(record)


if __name__=='__main__':unittest.main()
