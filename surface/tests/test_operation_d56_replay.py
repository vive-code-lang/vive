"""Keep D56 execution receipts linked to the independent behavior receivers."""
import json
from pathlib import Path
import unittest
from surface.tests.operations.settlement.evidence import validate as generation
from surface.tests.operations.settlement.nested.source.ordering.evidence import validate as ordering

RESULTS=Path(__file__).resolve().parents[2]/'docs/spec/results'

class OperationD56Replay(unittest.TestCase):
    def test_matching_source_replays_preserve_all_independent_observations(self):
        record=json.loads((RESULTS/'surface-operation-d56-replay.json').read_text())
        self.assertEqual(record['status'],'passed')
        self.assertEqual([p['profile'] for p in record['profiles']],['generation','legacy-order'])
        for row in record['profiles']:
            self.assertLessEqual(set(row['replace_top_level']),{'source_kind','source_revision','core_tools_built_from','limits'})
            run={**json.loads((RESULTS/row['base_report']).read_text()),**row['replace_top_level']}
            self.assertEqual(run['source_revision'],'8217c55a65dbf85d1b2d961564a3b007a9aa189f')
            if row['profile']=='generation':generation(run,planned=True,generation=True,source='generation')
            else:ordering(run)
