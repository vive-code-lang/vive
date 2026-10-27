"""Retained forwarding reports must preserve every independently expected row."""
import copy
import json
from pathlib import Path
import unittest

from surface.tests.modules.forwarders.evidence import validate

ROOT = Path(__file__).resolve().parents[2]


class ForwardingEvidence(unittest.TestCase):
    def test_full_reports_and_corruption_controls(self):
        evidence = json.loads((ROOT/'docs/spec/results/surface-static-forwarding.json').read_text())
        validate(evidence)
        for change in ('value', 'trap', 'lane', 'duplicate', 'source', 'tools', 'total',
                       'refusal', 'origin', 'mutation', 'command', 'status', 'sanitizer',
                       'api-order', 'api-domain', 'api-tag', 'api-formal', 'peer-freeze'):
            with self.subTest(change=change):
                edited = copy.deepcopy(evidence); run = edited['runs']['clang']
                rows = run['native']['asymmetric-order-inline-O2']
                if change == 'value': rows[0]['observed']['words'] = [4]
                elif change == 'trap': rows[-1]['observed']['words'] = [0]
                elif change == 'lane': run['native'].pop('bindings-zero-shared-sanitized')
                elif change == 'duplicate': rows[-1] = copy.deepcopy(rows[0])
                elif change == 'source': run['source_state_end']['commit'] = '0'*40
                elif change == 'tools': run['core_tools_built_from'] = '0'*40
                elif change == 'total': run['reference_observations'] -= 1
                elif change == 'refusal': run['rejections'].pop()
                elif change == 'origin': run['rejections'][0]['observed']['source'] = 'other.vive'
                elif change == 'mutation': run['controls'][-1]['detected'] = False
                elif change == 'command': run['commands'].pop()
                elif change == 'status': run['commands'][1]['exit_code'] = 1
                elif change == 'sanitizer': run['sanitizer_execution_stderr_audit']['nonempty'] = ['runtime error']
                elif change == 'api-order':
                    run['apis']['asymmetric']['functions']['order']['parameters'].reverse()
                elif change == 'api-domain': run['apis']['direct-name-1']['domains']['policy.Code'] = [0,8]
                elif change == 'api-tag': run['apis']['direct-name-1']['sums']['policy.Report'].reverse()
                elif change == 'api-formal':
                    run['apis']['bindings']['functions']['reverse']['parameters'][0][0] = 'right'
                else: run['asymmetric_freeze'] = 'unknown'
                with self.assertRaises(AssertionError):
                    validate(edited)


if __name__ == '__main__':
    unittest.main()
