"""Freeze actual public routes and distinguish inspection from admission."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

HERE = Path(__file__).resolve().parents[1] / 'libraries/multi-output/admission'


def validate(data):
    assert data['status'] == 'frozen-before-closed-tool-receiver'
    assert data['admission'] == 'normal-closed'
    assert data['corpus'] == 'faults.json' and data['corpus_freeze'] == '3ee094f8'
    assert data['modules'] == len(json.loads((HERE / 'faults.json').read_text())['families']) == 16
    routes = {r['id']: r for r in data['routes']}
    refusals = {'check', 'api', 'context', 'inline', 'shared', 'edit-apply'}
    assert len(routes) == len(data['routes']) == 8
    assert set(routes) == refusals | {'edit-inspect', 'core-api'}
    for name in refusals:
        assert routes[name] == dict(id=name, exit_code=2, status='rejected', diagnostic='S_LIBRARY')
    assert routes['edit-inspect'] == dict(id='edit-inspect', exit_code=0,
        validation='surface-check-failed', diagnostic='S_LIBRARY', core_admission='not-run')
    assert routes['core-api'] == dict(id='core-api', exit_code=0,
        projection='actual-visible-deliver-only', source_admission=False, execution_authority=False)
    assert data['planned'] == dict(tool_operations=128, refusals=96, semantic_failure_inspections=16,
        core_projections=16, provider_checks=16, provider_queries=16, version_commands=2, commands=162)


class WordToolContract(unittest.TestCase):
    def test_frozen_public_routes_preserve_inspection_and_authority_distinctions(self):
        validate(json.loads((HERE / 'tools.json').read_text()))

    def test_missing_route_successful_inspection_or_false_authority_is_rejected(self):
        for defect in ('route', 'inspection', 'authority', 'refusal'):
            data = json.loads((HERE / 'tools.json').read_text())
            if defect == 'route':
                data['routes'].pop()
            elif defect == 'inspection':
                data['routes'][5]['validation'] = 'surface-check-passed'
            elif defect == 'authority':
                data['routes'][7]['execution_authority'] = True
            else:
                data['routes'][0]['exit_code'] = 0
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                validate(data)


if __name__ == '__main__':
    unittest.main()
