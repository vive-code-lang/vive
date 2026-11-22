"""Named scalar reports extend publication only, not loop ownership permission."""
from contextlib import contextmanager
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, export, load

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT/'surface/tests/resources/iteration-local-outcomes'
OWNERS = ROOT/'surface/tests/resources/iteration-local-owners'
LEGACY = ROOT/'surface/tests/resources/count-iteration'
spec = importlib.util.spec_from_file_location('iteration_outcome_sources', PACKET/'sources.py')
sources = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sources)
CASES = json.loads((PACKET/'CASES.json').read_text())
NEGATIVES = json.loads((PACKET/'NEGATIVES.json').read_text())


class IterationLocalOutcomes(unittest.TestCase):
    @staticmethod
    def interface(path):
        result = subprocess.run([ROOT/'core/.lake/build/bin/declarations', '--snapshot', path],
                                capture_output=True, text=True, timeout=120)
        if result.returncode:
            raise RuntimeError('declarations actual exit '+str(result.returncode)+'\n'+result.stdout+result.stderr)
        return json.loads(result.stdout)['interface']

    @classmethod
    def setUpClass(cls):
        cls.provider = OWNERS/'provider-native.vive'
        cls.projection = cls.interface(cls.provider)
        cls.legacy_provider = LEGACY/'preserved/provider.vive'
        cls.legacy_projection = cls.interface(cls.legacy_provider)

    @contextmanager
    def checked(self, source, *, legacy=False):
        with tempfile.TemporaryDirectory() as directory:
            graph = Path(directory)
            entry = graph/'source.vive'
            entry.write_text(source)
            provider = Provider.for_source(self.legacy_provider if legacy else self.provider,
                self.legacy_projection if legacy else self.projection, output_directory=graph)
            yield load(entry, provider, source=source), graph

    def core_admits(self, checked, graph, label):
        for mode in ('inline', 'shared'):
            core, mappings = export(checked, 'run', calls=mode)
            self.assertTrue(mappings)
            target = graph/(label+'-'+mode+'.vive')
            target.write_text(core)
            result = subprocess.run([ROOT/'core/.lake/build/bin/vive', 'check', target],
                                    capture_output=True, text=True, timeout=120)
            self.assertEqual(result.returncode, 0,
                'Core actual exit '+str(result.returncode)+'\n'+result.stdout+result.stderr)

    def test_count_while_and_unrolled_keep_exact_scalar_report_api_and_core(self):
        apis = []
        for treatment in ('count', 'while', 'unrolled'):
            with self.subTest(treatment=treatment), \
                    self.checked(sources.source(treatment, repo=ROOT)) as (checked, graph):
                api = checked.api('run')
                apis.append(api)
                self.assertEqual(api['functions']['run']['parameters'], [['limit','Count'],['mode','Mode']])
                self.assertEqual(api['functions']['run']['result'], 'Report')
                self.assertEqual(api['sums'], {'Report':CASES['source_report']['arms']})
                self.assertEqual(api['domains'], {'Count':[0,3], 'Mode':[0,4], 'Total':[0,255], 'Code':[0,63]})
                self.assertNotIn('resources', api)
                self.assertNotIn('surface_only', api['functions']['run'])
                self.assertNotIn('access', api['functions']['run'])
                self.core_admits(checked, graph, treatment)
        self.assertEqual(apis[0], apis[1])
        self.assertEqual(apis[0], apis[2])
        # Three-word transport, publication and native trace expectations belong
        # to the independently frozen runtime packet, not emitted-code guesses.

    def test_copyable_record_result_preserves_loop_custody(self):
        self.assertEqual(NEGATIVES['new_output_recipes'],
                         ['record-payload','result-record','nested-outcome'])
        for kind in NEGATIVES['new_output_recipes']:
            with self.subTest(output=kind):
                source = sources.excluded_output_source(kind, repo=ROOT)
                correction = json.loads((PACKET/'EXCLUSION-CORRECTIONS.json').read_text())
                self.assertEqual(correction['parent_packet'], '60c8cdd4414224be45f11816b62b74755ee983fc')
                if kind in correction['cases']:
                    before, after = correction['replace']
                    self.assertEqual(source.count(before), 1)
                    source = source.replace(before, after, 1)
                if kind == 'nested-outcome':
                    with self.assertRaises(Diagnostic) as caught, self.checked(source):
                        pass
                    self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')
                else:
                    with self.checked(source) as (checked, graph):
                        self.core_admits(checked, graph, kind)

    def test_exact_historical_report_source_has_separate_additive_admission(self):
        adoption = NEGATIVES['additive_adoption']
        self.assertEqual(adoption['historical_path'],
                         'surface/tests/resources/count-iteration/rejections/cases.json')
        rows = json.loads((ROOT/adoption['historical_path']).read_text())['cases']
        row = next(row for row in rows if row['id']==adoption['id'])
        self.assertEqual(row['intended_R1'], {'status':'rejected','code':'S_RESOURCE'})
        initial = json.loads((OWNERS/'ADDITIONS.json').read_text())['historical_report_control']
        self.assertEqual(initial['id'], row['id'])
        source, = row['files'].values()
        with self.checked(source, legacy=True) as (checked, graph):
            self.assertEqual(checked.api('run')['functions']['run']['result'], 'Report')
            self.assertEqual(checked.api('run')['sums']['Report'], CASES['source_report']['arms'])
            self.core_admits(checked, graph, 'historical-exact-source')


if __name__ == '__main__':
    unittest.main()
