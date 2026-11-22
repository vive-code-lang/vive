"""Iteration-local acquisition admission; independent runtime traces stay separate."""
from contextlib import contextmanager
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, export, load

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT/'surface/tests/resources/iteration-local-owners'
LEGACY = ROOT/'surface/tests/resources/count-iteration'
spec = importlib.util.spec_from_file_location('iteration_owner_sources', PACKET/'sources.py')
sources = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sources)
NEGATIVES = json.loads((PACKET/'NEGATIVES.json').read_text())


class IterationLocalOwners(unittest.TestCase):
    @staticmethod
    def interface(path):
        result = subprocess.run([ROOT/'core/.lake/build/bin/declarations','--snapshot',path],
                                capture_output=True,text=True,timeout=120)
        if result.returncode:
            raise RuntimeError('declarations actual exit '+str(result.returncode)+'\n'+result.stdout+result.stderr)
        return json.loads(result.stdout)['interface']

    @classmethod
    def setUpClass(cls):
        cls.provider = PACKET/'provider-native.vive'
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
            yield load(entry,provider,source=source),graph

    def core_admits(self, checked, graph, label):
        for calls in ('inline','shared'):
            with self.subTest(calls=calls):
                core,mappings = export(checked,'run',calls=calls)
                self.assertTrue(mappings)
                target = graph/(label+'-'+calls+'.vive')
                target.write_text(core)
                result = subprocess.run([ROOT/'core/.lake/build/bin/vive','check',target],
                                        capture_output=True,text=True,timeout=120)
                self.assertEqual(result.returncode,0,'Core actual exit '+str(result.returncode)+'\n'+result.stdout+result.stderr)

    def test_unrolled_count_and_while_keep_scalar_api_and_checked_core(self):
        apis = []
        for treatment in ('unrolled','count','while'):
            with self.subTest(treatment=treatment),self.checked(sources.source(treatment)) as (checked,graph):
                api = checked.api('run')
                apis.append(api)
                self.assertEqual([name for name,_ in api['functions']['run']['parameters']],['limit','mode'])
                self.assertNotIn('resources',api)
                self.assertNotIn('access',api['functions']['run'])
                self.assertEqual(checked.functions['read_reader']['access'],{'reader':'edit'})
                self.assertEqual(checked.functions['close_reader']['access'],{'reader':'take'})
                self.core_admits(checked,graph,treatment)
        self.assertEqual(apis[0],apis[1])
        self.assertEqual(apis[0],apis[2])
        # No emitted-label/count checks stand in for selected cleanup or latch
        # behavior: the frozen nine-row runtime gate owns those expectations.

    def test_loop_local_duties_must_be_discharged(self):
        self.assertEqual(len(NEGATIVES['ids']),15)
        for kind in NEGATIVES['ids']:
            with self.subTest(case=kind):
                if kind in {'second-owner', 'stored-result', 'using-body', 'acquiring-helper-body',
                            'acquiring-while-condition', 'nested-endpoint', 'incoming-owner', 'public-count-family'}:
                    with self.checked(sources.negative_source(kind)):
                        pass
                    continue
                with self.assertRaises(Diagnostic) as caught:
                    with self.checked(sources.negative_source(kind)):
                        pass
                categories = (('S_LIBRARY',) if kind == 'value-mode' else
                              ('S_RESOURCE','S_SCOPE','S_OPERATION','S_TYPE','S_UNSUPPORTED',
                               'S_VISIBILITY','S_SIGNATURE','S_INFERENCE'))
                self.assertIn(caught.exception.code,categories,str(caught.exception))
                # A broken fixture/parser refusal must not count as semantic rejection.
                self.assertNotEqual(caught.exception.code,'S_SYNTAX')

    def test_nested_loop_acquisitions_lower_with_their_own_back_edges(self):
        with self.checked((PACKET/'nested-body.vive').read_text()) as (checked, graph):
            self.core_admits(checked, graph, 'nested')

if __name__ == '__main__':
    unittest.main()
