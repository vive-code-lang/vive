"""Private phase admission uses actual split/stored transfer facts and terminals."""
from contextlib import contextmanager
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, export, load
from surface.tools import context

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT/'surface/tests/resources/iteration-local-phases'


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


sources = module('iteration_private_phases', PACKET/'source_corrections.py')
finalizers = module('iteration_phase_bad_terminal', PACKET/'finalizer_outputs.py')
CASES = json.loads((PACKET/'CASES.json').read_text())
ADOPTION = json.loads((PACKET/'ADOPTION.json').read_text())


class IterationLocalPhases(unittest.TestCase):
    @staticmethod
    def interface(path):
        result = subprocess.run([ROOT/'core/.lake/build/bin/declarations', '--snapshot', path],
                                capture_output=True, text=True, timeout=120)
        if result.returncode:
            raise RuntimeError('declarations actual exit '+str(result.returncode)+'\n'+result.stdout+result.stderr)
        return json.loads(result.stdout)['interface']

    @classmethod
    def setUpClass(cls):
        cls.provider_text = sources.native_provider()
        cls.provider_interface = cls.interface(PACKET/'provider-native.vive')

    @contextmanager
    def checked(self, text, *, bad_provider=False):
        with tempfile.TemporaryDirectory() as directory:
            graph = Path(directory)
            library = graph/'provider.vive'
            library.write_text(finalizers.provider(repo=ROOT) if bad_provider else self.provider_text)
            interface = self.interface(library) if bad_provider else self.provider_interface
            provider = Provider.for_source(library, interface, output_directory=graph)
            entry = graph/'source.vive'
            entry.write_text(text)
            yield load(entry, provider, source=text), graph

    def assert_api(self, checked):
        api = checked.api('run')
        self.assertEqual(api['functions']['run'], {
            'parameters':[['limit','Count'],['mode','Mode']],
            'result':{'Result':['Total','Code']}})
        self.assertEqual(api['domains'], {'Count':[0,2], 'Mode':[0,1], 'Total':[0,2], 'Code':[0,63]})
        self.assertNotIn('resources', api)
        self.assertNotIn('sums', api)
        return api

    def core_admits(self, checked, graph):
        for mode in ('inline','shared'):
            core, mappings = export(checked, 'run', calls=mode)
            self.assertTrue(mappings)
            path = graph/(mode+'.vive')
            path.write_text(core)
            result = subprocess.run([ROOT/'core/.lake/build/bin/vive', 'check', path],
                                    capture_output=True, text=True, timeout=120)
            self.assertEqual(result.returncode, 0,
                'Core actual exit '+str(result.returncode)+'\n'+result.stdout+result.stderr)

    def test_count_while_and_unrolled_preserve_exact_api_transfer_and_core(self):
        apis = []
        for treatment in ('unrolled','count','while'):
            with self.subTest(treatment=treatment), self.checked(sources.source(treatment)) as (checked, graph):
                apis.append(self.assert_api(checked))
                for source, physical in (('WriterClean','Clean'),('WriterDirty','Dirty'),('WriterUncertain','Uncertain')):
                    self.assertEqual(checked.observation['owner_types'][source], physical)
                self.assertIsNone(checked.observation['providers']['queue']['stored'])
                self.assertEqual(checked.observation['providers']['flush_outcome']['stored']['type'], 'WriteState')
                self.assertEqual(checked.functions['queue']['access'], {'owner':'take'})
                self.assertEqual(checked.functions['flush_outcome']['access'], {'owner':'take'})
                details = context.describe(checked, 'run', dependencies=True)
                for resource, terminal in (('WriterClean','close_clean'),('WriterDirty','discard_dirty'),
                                           ('WriterUncertain','release_uncertain')):
                    self.assertEqual(details['resources'][resource]['trap_finalizer'], terminal)
                self.core_admits(checked, graph)
        self.assertEqual(apis[0], apis[1])
        self.assertEqual(apis[0], apis[2])

    def test_loop_local_duties_must_be_discharged(self):
        self.assertEqual(len(CASES['source_refusals']), 8)
        for kind in CASES['source_refusals']:
            with self.subTest(case=kind):
                if kind in {'nested-loop', 'public-phase'}:
                    with self.checked(sources.negative_source(kind)):
                        pass
                    continue
                with self.assertRaises(Diagnostic) as caught:
                    with self.checked(sources.negative_source(kind)):
                        pass
                self.assertIn(caught.exception.code,
                    ('S_RESOURCE','S_SCOPE','S_TYPE','S_LIBRARY','S_SIGNATURE','S_UNSUPPORTED','S_VISIBILITY'))
                self.assertNotEqual(caught.exception.code, 'S_SYNTAX')

    def test_owned_finalizer_designation_has_separate_global_refusal(self):
        adoption = json.loads((ROOT/'surface/tests/resources/finalizer-owned-results/ADOPTION.json').read_text())
        historical = json.loads((ROOT/adoption['historical']['path']).read_text())
        # Preserve the old unrolled Source/API-positive forecast: issue450 adds
        # an earlier global designation rule, not a correction to that receipt.
        self.assertIn('May admit', historical['current_baseline_hypotheses']['unrolled_Source_API'])
        controls = ADOPTION['finalizer_controls']
        self.assertIn('must admit', controls['bad_using']['baseline'])
        self.assertIn('must admit', controls['unused_bad_member']['baseline'])
        expected = adoption['new_expectation']
        for kind in expected['recipes']:
            def source(treatment):
                if kind=='bad_using':
                    return sources.correct(finalizers.source(treatment, repo=ROOT))
                return sources.source(treatment)+controls[kind]['source_append']
            name = 'bad_close_source' if kind=='bad_using' else 'bad_unused'
            resource = 'WriterClean' if kind=='bad_using' else 'WriterUnused'
            for treatment in expected['treatments']:
                text = source(treatment)
                lines = text.splitlines()
                line = next(i for i,value in enumerate(lines,1)
                            if value==f'resource {resource} using {name};')
                column = lines[line-1].index(name)+1
                with self.subTest(control=kind,treatment=treatment), self.assertRaises(Diagnostic) as caught:
                    with self.checked(text, bad_provider=True):
                        pass
                self.assertEqual(caught.exception.code, expected['code'])
                self.assertEqual(caught.exception.message, expected['message'])
                self.assertEqual((caught.exception.token.line,caught.exception.token.column), (line,column))


if __name__ == '__main__':
    unittest.main()
