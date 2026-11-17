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

    def test_fifteen_frozen_semantic_neighbors_remain_refused(self):
        self.assertEqual(len(NEGATIVES['ids']),15)
        for kind in NEGATIVES['ids']:
            with self.subTest(case=kind),self.assertRaises(Diagnostic) as caught:
                with self.checked(sources.negative_source(kind)):
                    pass
            categories = (('S_LIBRARY',) if kind == 'value-mode' else
                          ('S_RESOURCE','S_SCOPE','S_OPERATION','S_TYPE','S_UNSUPPORTED',
                           'S_VISIBILITY','S_SIGNATURE','S_INFERENCE'))
            self.assertIn(caught.exception.code,categories,str(caught.exception))
            # A broken fixture/parser refusal must not count as semantic rejection.
            self.assertNotEqual(caught.exception.code,'S_SYNTAX')

    def test_additive_nested_body_does_not_inherit_top_level_permission(self):
        additions = json.loads((PACKET/'ADDITIONS.json').read_text())
        self.assertEqual(additions['parent_packet'],'112518708ac64f2e81d1721285791b66cdfad5ce')
        for row in additions['rows']:
            with self.subTest(additive=row['id']),self.assertRaises(Diagnostic) as caught:
                with self.checked((PACKET/row['source']).read_text()):
                    pass
            self.assertIn(caught.exception.code,('S_RESOURCE','S_SCOPE','S_UNSUPPORTED'),str(caught.exception))

    def test_original_helper_header_and_preheader_contracts_are_unchanged(self):
        # Reuse the maintained physical sources and actual Reader projection;
        # these are retained admission controls, not new runtime histories.
        for treatment in ('candidate','while'):
            path = LEGACY/'acquirers/top-level'/(treatment+'.vive')
            with self.subTest(preheader=treatment),self.checked(path.read_text(),legacy=True):
                pass
        # Direct settlement alone does not widen the enclosing output profile:
        # the original Report-returning row remains a refusal, not a skipped test.
        report_row = next(row for row in json.loads((LEGACY/'rejections/cases.json').read_text())['cases']
                          if row['id']=='acquire-without-entry-owner-in-loop')
        report_source, = report_row['files'].values()
        with self.assertRaises(Diagnostic) as caught:
            with self.checked(report_source,legacy=True):
                pass
        self.assertIn(caught.exception.code,('S_RESOURCE','S_SCOPE','S_UNSUPPORTED'),str(caught.exception))
        frozen = json.loads((LEGACY/'acquirers/refusals.json').read_text())['cases']
        wanted = set(NEGATIVES['historical_controls'][0]['ids'])
        self.assertEqual(len(wanted),5)
        for row in frozen:
            if row['id'] not in wanted:
                continue
            self.assertEqual(len(row['files']),1)
            source, = row['files'].values()
            with self.subTest(historical=row['id']),self.assertRaises(Diagnostic) as caught:
                with self.checked(source,legacy=True):
                    pass
            self.assertIn(caught.exception.code,('S_RESOURCE','S_SCOPE','S_OPERATION','S_UNSUPPORTED'),str(caught.exception))


if __name__ == '__main__':
    unittest.main()
