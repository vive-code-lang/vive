"""Source replays retain all independently expected receiver observations."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.operations.settlement.evidence import validate

RESULTS=Path(__file__).resolve().parents[2]/'docs/spec/results'


class OperationSourceEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report=json.loads((RESULTS/'surface-nested-source-runtime.json').read_text())

    def test_replay_changes_only_the_actual_source_tool_and_scope_fields(self):
        self.assertEqual([p['source'] for p in self.report['profiles']],['inferred','explicit','generation','ambient','ambient'])
        for profile in self.report['profiles']:
            self.assertEqual(set(profile['replace_top_level']),
                             {'source_kind','source_revision','core_tools_built_from','limits'})
            base=json.loads((RESULTS/profile['base_report']).read_text())
            replay={**base,**profile['replace_top_level']}
            replacements=profile.get('replace_command_fields',{})
            self.assertTrue(set(replacements)<={c['label'] for c in base['commands'] if c['label'].endswith('-export')})
            for fields in replacements.values():
                self.assertEqual(set(fields),{'stdout_bytes'})
                self.assertGreater(fields['stdout_bytes'],0)
            replay['commands']=[{**c,**replacements.get(c['label'],{})} for c in base['commands']]
            ambient=profile['source']=='ambient'
            validate(replay,planned=True,generation=profile['source']=='generation',source=profile['source'],
                     ambient=ambient,ambient_refusal=profile.get('ambient_refusal',False))
            self.assertEqual(replay['source_revision'],'3cbda2fd256ea077b8f1dce1abb4f6943d4fe5db' if ambient else
                             'e324a7c3cd20dca82142b81a657dd156f3dc301e')

    def test_wrong_source_profile_and_swapped_results_are_rejected(self):
        profile=next(p for p in self.report['profiles'] if p['source']=='generation')
        original={**json.loads((RESULTS/profile['base_report']).read_text()),**profile['replace_top_level']}
        for mutation in ('source-profile','reordered'):
            record=deepcopy(original)
            if mutation=='source-profile':record['source_kind']='experimental nested source: inferred'
            else:
                rows=record['observations']['baseline-reference']
                for row in rows:row['words'][0],row['words'][2]=row['words'][2],row['words'][0]
                next(c for c in record['commands'] if c['label']=='baseline-reference')['stdout']='\n'.join(map(json.dumps,rows))+'\n'
            with self.subTest(mutation=mutation),self.assertRaises(AssertionError):
                validate(record,planned=True,generation=True,source='generation')


if __name__=='__main__':unittest.main()
