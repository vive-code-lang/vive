"""Fresh Core replays preserve complete receipts and the independently held frames."""
import json
from pathlib import Path
import unittest

from surface.tests.operations.settlement.evidence import validate as settlement
from surface.tests.operations.settlement.nested.continuations import validate as forced
from surface.tests.operations.settlement.nested.source.evidence import validate_edits
from surface.tests.operations.settlement.nested.source.ordering.evidence import validate as ordering
from surface.tests.operations.settlement.nested.source.integration.public_evidence import validate_source
from surface.tests.operations.split.evidence import validate as split
from surface.tests.operations.whole_read.staged.evidence import validate as staged
from surface.tests.retained_evidence.test_operation_whole_read_boundary import validate as boundary

ROOT = Path(__file__).resolve().parents[3]
REVISION = '3ac27ee9'  # Full exact revision is retained in the record.


class StagedReconciliation(unittest.TestCase):
    def test_fourteen_actual_replays_reconstruct_complete_receipts(self):
        record = json.loads((ROOT / 'docs/research/results/operation-stages-reconciled.json').read_text())
        self.assertEqual(record['status'], 'passed')
        self.assertEqual(record['working_changes'], [])
        self.assertTrue(record['source_and_tools'].startswith(REVISION))
        profiles = {r['profile']: r for r in record['profiles']}
        self.assertEqual(len(profiles), 14)
        self.assertEqual(set(profiles), {'staged-core', 'staged-units', 'whole-boundary',
            'tools', 'inferred', 'explicit', 'generation', 'ambient', 'ambient-refusal',
            'forced', 'ordering', 'edits', 'split', 'split-refusal'})
        for name, row in profiles.items():
            self.assertEqual(set(row), {'profile', 'base_report', 'update_legacy_source'})
            self.assertEqual(row['update_legacy_source'], name == 'tools')
            path = {'staged-core': 'docs/research/results/staged-whole-read-core.json',
                'staged-units': 'docs/research/results/staged-whole-read-surface-units.json',
                'whole-boundary': 'docs/research/results/operation-composition-public-boundaries.json'
                }.get(name, 'docs/spec/results/nested-public/' + name + '.json')
            self.assertEqual(row['base_report'], path)
            run = json.loads((ROOT / path).read_text())
            run.update(source_revision=record['source_and_tools'], core_tools_built_from=record['source_and_tools'])
            if name == 'tools':
                run['legacy']['source_revision'] = record['source_and_tools']
                validate_source(run)
            elif name.startswith('staged-'): staged(run, surface_units=name == 'staged-units')
            elif name == 'whole-boundary': boundary(run, frame_details=True, public_source=True)
            elif name == 'forced': forced(run, source=True, provider_scoped=True, public_source=True)
            elif name == 'ordering': ordering(run, candidate='scoped-branches', public_source=True)
            elif name == 'edits': validate_edits(run, provider_scoped=True, public_source=True)
            elif name.startswith('split'):
                split(run, nested_source='helper-refusal' if name.endswith('refusal') else 'helper', public_source=True)
            else:
                settlement(run, planned=True, source=name.split('-')[0], generation=name == 'generation',
                    ambient=name.startswith('ambient'), ambient_refusal=name == 'ambient-refusal',
                    provider_scoped=True, public_source=True)

    def test_peer_control_keeps_real_entry_observations_and_denied_allocations(self):
        record = json.loads((ROOT / 'docs/research/results/core-read-continuations-replayed.json').read_text())
        self.assertEqual(record['status'], 'passed')
        self.assertTrue(record['source_and_tools'].startswith(REVISION))
        self.assertEqual(record['working_changes'], [])
        self.assertEqual([r['profile'] for r in record['runs']], ['clang_O2', 'sanitized'])
        ordinary = record['runs'][0]
        for run in record['runs']:
            self.assertEqual(run['exit_code'], 0)
            self.assertEqual(run['result'], dict(admission='checked 25 typed procedures',
                ordinary=20, denied=20, reference=40, generated_c_bytes=15799))
            for field in ('inputs', 'reference', 'native', 'custody', 'refusals'):
                self.assertEqual(run[field], ordinary[field])
            self.assertEqual(len(run['inputs'].splitlines()), 40)
            self.assertEqual(len(run['native'].splitlines()), 40)
            self.assertEqual(len(run['reference'].splitlines()), 40)
            for role in ('on_pending', 'on_late', 'on_ready', 'on_retired'):
                self.assertIn(role + ' slot=', run['reference'])
            denied = [line.split('\t') for line in run['reference'].splitlines() if line.split('\t')[3] == '1']
            self.assertEqual(len(denied), 20)
            self.assertTrue(all(fields[4:7] == ['-', 'false', ''] for fields in denied))
            self.assertIn('target_first\tpc=0\tack=slot3', run['custody'])
            self.assertIn('late_ack\tpc=2\tdata=slot9', run['custody'])
            self.assertIn('recycle\tpc=4\tdata=slot9', run['custody'])
            self.assertEqual(set(run['refusals']), {'missing_ack', 'joined_before_settlement', 'reuse_before_ack'})
            self.assertTrue(all(text.startswith('$RUNS/') for text in run['refusals'].values()))


if __name__ == '__main__':
    unittest.main()
