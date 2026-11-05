"""Host classification never erases independent visibility or type facts."""
from copy import deepcopy
import gzip
import json
from pathlib import Path
import unittest
from surface.tests.interfaces.host_kind_evidence import validate

ROOT = Path(__file__).resolve().parents[3]
RESULTS = ROOT/'docs/research/results/host-kinds'


class HostKindEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.baseline, cls.candidate = [json.loads(gzip.decompress((RESULTS/(name+'.json.gz')).read_bytes()))
                                      for name in ('baseline', 'candidate')]

    def test_both_actual_query_engines_preserve_frozen_facts(self):
        self.assertEqual(validate(self.baseline, self.candidate),
                         dict(checked_queries_per_phase=12, refusals_per_phase=2, runtime=False, source=False))

    def changed_query(self, label, mutate):
        data = deepcopy(self.candidate)
        row = next(q for q in data['queries'] if q['label']==label)
        mutate(row['actual'])
        command = next(c for c in data['commands'] if c['label']==label)
        command['stdout'] = json.dumps(row['actual'])
        return data

    def test_missing_false_or_integer_host_marker_fails(self):
        for value in (None, False, 1):
            def mutate(q):
                row = next(n for n in q['nominals'] if n['name']=='Flat')
                if value is None: row.pop('hostView')
                else: row['hostView'] = value
            with self.subTest(value=value), self.assertRaises(ValueError):
                validate(self.baseline, self.changed_query('definitions-public-compiled', mutate))

    def test_shape_identical_ordinary_record_cannot_gain_host_authority(self):
        def mutate(q):
            next(n for n in q['nominals'] if n['name']=='Plain')['hostView'] = True
        with self.assertRaises(ValueError):
            validate(self.baseline, self.changed_query('definitions-public-compiled', mutate))

    def test_private_fields_and_resource_opacity_cannot_be_widened(self):
        for name in ('Hidden', 'Lease'):
            def mutate(q):
                next(n for n in q['nominals'] if n['name']==name)['constructible'] = True
            with self.subTest(name=name), self.assertRaises(ValueError):
                validate(self.baseline, self.changed_query('definitions-public-compiled', mutate))

    def test_missing_queries_failed_refresh_or_wrong_paths_fail(self):
        for kind in ('missing', 'refresh', 'path'):
            data = deepcopy(self.candidate)
            if kind=='missing': data['queries'].pop()
            elif kind=='refresh': data['commands'][0]['returncode'] = 1
            else: data['commands'][1]['argv'][-1] = '$VIVE_ROOT/unrelated.vive'
            with self.subTest(kind=kind), self.assertRaises(ValueError): validate(self.baseline, data)

    def test_failed_authored_baselines_are_never_complete_receipts(self):
        for name in ('failed-private-host', 'failed-resource-visibility', 'failed-stale-wrapper'):
            failed = json.loads(gzip.decompress((RESULTS/(name+'.json.gz')).read_bytes()))
            with self.subTest(name=name), self.assertRaises(ValueError): validate(failed, self.candidate)

    def test_revision_relabeling_and_malformed_executables_fail(self):
        for kind in ('old-tools', 'relabelled-source', 'nonstring-executable', 'empty-executable'):
            data = deepcopy(self.candidate)
            if kind=='old-tools': data['core_tools_built_from'] = self.baseline['core_tools_built_from']
            elif kind=='relabelled-source': data['source_revision'] = data['query_dependency_refresh_revision'] = '0'*40
            else:
                executable = data['commands'][0]['argv'][0]
                for command in data['commands']:
                    if command['argv'][0]==executable:
                        command['argv'][0] = 77 if kind=='nonstring-executable' else ''
            with self.subTest(kind=kind), self.assertRaises(ValueError): validate(self.baseline, data)


if __name__=='__main__':
    unittest.main()
