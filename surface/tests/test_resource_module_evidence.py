"""A passed label cannot hide wrong custody, missing lanes or stale evidence."""
import copy
import json
from pathlib import Path
import unittest

from surface.tests.modules.resources.evidence import validate, validate_emissions

ROOT = Path(__file__).resolve().parents[2]


class ResourceModuleEvidence(unittest.TestCase):
    def test_every_literal_row_and_refusal_keeps_its_original_contract(self):
        evidence = json.loads((ROOT/'docs/spec/results/surface-resource-modules.json').read_text())
        validate(evidence)
        for change in ('value', 'owner', 'order', 'live', 'trap', 'reference', 'profile',
                       'duplicate', 'source', 'tools', 'grant', 'grant-diagnostic', 'transform',
                       'origin', 'refusal', 'library', 'mutation', 'sanitizer'):
            with self.subTest(change=change):
                edited = copy.deepcopy(evidence); run = edited['runs']['clang']
                rows = run['native']['entry-run-inline-O2']
                if change == 'value': rows[0]['observed']['words'][1] = 9
                elif change == 'owner': rows[0]['observed']['events'][2] = 'read:inner:ok:5'
                elif change == 'order': rows[0]['observed']['events'][-2:] = rows[0]['observed']['events'][-2:][::-1]
                elif change == 'live': rows[0]['observed']['live'] = [True, False]
                elif change == 'trap':
                    next(row for row in rows if row['observed']['status']=='trap')['observed']['words'] = [0]
                elif change == 'reference': run['reference']['clean-mirrored-shared'][0]['observed']['words'][1] = 9
                elif change == 'profile': run['native'].pop('clean-mirrored-shared-sanitized')
                elif change == 'duplicate': rows[-1] = copy.deepcopy(rows[0])
                elif change == 'source': run['source_state_end']['tracked_clean'] = False
                elif change == 'tools': run['core_tools_built_from'] = '0'*40
                elif change == 'grant': run['grants'].pop()
                elif change == 'grant-diagnostic': run['grant_diagnostic_audit']['empty_stdout'] = False
                elif change == 'transform': run['rejection_transforms'][-1]['occurrences'] = 1
                elif change == 'origin': run['rejections'][-1]['diagnostic']['source'] = 'entry.vive'
                elif change == 'refusal': run['rejections'].pop()
                elif change == 'library': run['missing_library']['code'] = 'S_TYPE'
                elif change == 'mutation': run['controls'][0]['admitted'] = False
                else: run['sanitizer_execution_stderr_audit']['nonempty'] = ['runtime error']
                with self.assertRaises(AssertionError): validate(edited)

    def test_prior_single_file_emissions_have_separate_provenance(self):
        evidence = json.loads((ROOT/'docs/spec/results/surface-resource-module-emissions.json').read_text())
        validate_emissions(evidence)
        edited = copy.deepcopy(evidence); edited['comparisons'].pop()
        with self.assertRaises(AssertionError): validate_emissions(edited)


if __name__ == '__main__': unittest.main()
