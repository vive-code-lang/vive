"""Direct checked same-family transition matches inside an iteration."""
from contextlib import contextmanager
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, export, load

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT/'surface/tests/resources/iteration-local-transitions'
spec = importlib.util.spec_from_file_location('iteration_transition_sources', PACKET/'sources.py')
sources = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sources)


class IterationLocalTransitions(unittest.TestCase):
    @contextmanager
    def checked(self, text, *, legacy=False):
        with tempfile.TemporaryDirectory() as directory:
            graph = Path(directory)
            provider_path = graph/'provider.vive'
            provider_path.write_text((ROOT/'surface/tests/resources/count-iteration/preserved/provider.vive').read_text()
                                     if legacy else sources.native_provider(ROOT))
            snapshot = subprocess.run([
                ROOT/'core/.lake/build/bin/declarations', '--snapshot', provider_path],
                capture_output=True, text=True, timeout=120)
            self.assertEqual(snapshot.returncode, 0, snapshot.stdout+snapshot.stderr)
            provider = Provider.for_source(provider_path,
                json.loads(snapshot.stdout)['interface'], output_directory=graph)
            source_path = graph/'source.vive'
            source_path.write_text(text)
            yield load(source_path, provider, source=text), graph

    def core_admits(self, checked, graph):
        for mode in ('inline', 'shared'):
            core, mappings = export(checked, 'run', calls=mode)
            self.assertTrue(mappings)
            path = graph/(mode+'.vive')
            path.write_text(core)
            result = subprocess.run([ROOT/'core/.lake/build/bin/vive', 'check', path],
                                    capture_output=True, text=True, timeout=120)
            self.assertEqual(result.returncode, 0, result.stdout+result.stderr)

    def test_count_while_and_unrolled_keep_exact_api_and_actual_core(self):
        apis = []
        for treatment in ('count', 'while', 'unrolled'):
            with self.subTest(treatment=treatment), self.checked(sources.source(treatment)) as (checked, graph):
                api = checked.api('run')
                self.assertEqual(api['functions']['run'], {
                    'parameters': [['limit', 'Count'], ['mode', 'Mode']],
                    'result': {'Result': ['Total', 'Code']}})
                self.assertEqual(api['domains'], {'Count':[0,3], 'Mode':[0,3], 'Total':[0,255], 'Code':[0,63]})
                self.assertNotIn('Step', api.get('sums', {}))
                apis.append(api)
                self.core_admits(checked, graph)
        self.assertEqual(apis[0], apis[1])
        self.assertEqual(apis[0], apis[2])

    def test_eight_frozen_neighbors_still_refuse_semantically(self):
        negatives = json.loads((PACKET/'NEGATIVES.json').read_text())
        for kind in negatives['ids']:
            with self.subTest(case=kind), self.assertRaises(Diagnostic) as caught:
                with self.checked(sources.negative_source(kind)):
                    pass
            self.assertIn(caught.exception.code, (
                'S_RESOURCE', 'S_SCOPE', 'S_LIBRARY', 'S_TYPE',
                'S_SIGNATURE', 'S_UNSUPPORTED', 'S_VISIBILITY'))
            self.assertNotEqual(caught.exception.code, 'S_SYNTAX')

    def test_source_relay_does_not_inherit_stored_provider_permission(self):
        helper = '''relay_step(take owner:Reader,kind:Kind)->Step {
          return step_reader(owner,kind);
        }
        '''
        for treatment in ('unrolled', 'count', 'while'):
            source = sources.source(treatment).replace('pub run(', helper+'pub run(', 1)
            source = source.replace('match step_reader(h,kind_for(i,mode)) {',
                                    'match relay_step(h,kind_for(i,mode)) {')
            if treatment == 'unrolled':
                with self.checked(source) as (checked, graph):
                    self.core_admits(checked, graph)
            else:
                with self.subTest(treatment=treatment), self.assertRaises(Diagnostic) as caught:
                    with self.checked(source):
                        pass
                self.assertEqual(caught.exception.code, 'S_RESOURCE')

    def test_unused_historical_owner_sum_has_separate_source_core_admission(self):
        adoption = json.loads((PACKET/'ADOPTION.json').read_text())
        rows = json.loads((ROOT/adoption['historical_path']).read_text())['cases']
        row = next(row for row in rows if row['id'] == adoption['id'])
        self.assertEqual(row['intended_R1'], adoption['historical'])
        text, = row['files'].values()
        with self.checked(text, legacy=True) as (checked, graph):
            self.assertEqual(checked.api('run')['functions']['run']['result'], 'Report')
            self.core_admits(checked, graph)


if __name__ == '__main__':
    unittest.main()
