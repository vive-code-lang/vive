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


split_spec = importlib.util.spec_from_file_location('iteration_split_discriminator', PACKET/'split_discriminator.py')
split = importlib.util.module_from_spec(split_spec)
split_spec.loader.exec_module(split)


producer_spec = importlib.util.spec_from_file_location('iteration_producer_discriminator', PACKET/'producer_discriminator.py')
producer = importlib.util.module_from_spec(producer_spec)
producer_spec.loader.exec_module(producer)


class IterationLocalTransitions(unittest.TestCase):
    @contextmanager
    def checked(self, text, *, legacy=False, provider_source=None):
        with tempfile.TemporaryDirectory() as directory:
            graph = Path(directory)
            provider_path = graph/'provider.vive'
            provider_path.write_text(provider_source if provider_source is not None else
                ((ROOT/'surface/tests/resources/count-iteration/preserved/provider.vive').read_text()
                 if legacy else sources.native_provider(ROOT)))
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


    def test_split_provider_has_separate_checked_transfer_adoption(self):
        packet = json.loads((PACKET/'SPLIT-DISCRIMINATOR.json').read_text())
        provider = split.provider(repo=ROOT)
        # Positive first: validate actual binding and Core on the same split
        # provider before checking separately adopted loop admission.
        with self.checked(split.source('unrolled', repo=ROOT), provider_source=provider) as (checked, graph):
            actual = checked.observation['providers']['step_reader']
            expected = packet['physical_provider']
            self.assertEqual(actual['callee'], expected['callee'])
            self.assertIsNone(actual['stored'])
            for name in expected['owner_types_absent']:
                self.assertNotIn(name, checked.observation['owner_types'])
            self.assertEqual([{key:formal[key] for key in ('name','type','entry','ok','err')}
                              for formal in actual['formals']], expected['formals'])
            self.assertEqual(checked.functions['step_reader']['access'], {'reader':'take'})
            self.assertEqual(checked.functions['step_reader']['result'], 'Step')
            self.assertEqual(checked.api('run')['functions']['run'], {
                'parameters':[['limit','Count'],['mode','Mode']],
                'result':{'Result':['Total','Code']}})
            self.core_admits(checked, graph)
        adoption = json.loads((ROOT/'surface/tests/resources/iteration-local-phases/ADOPTION.json').read_text())
        historical = adoption['historical']['split']
        self.assertEqual(historical['revision'], '0833dc8d7b6faaa7dae359aa5129088c3744e7a7')
        for treatment in ('count','while'):
            self.assertEqual(packet['expectations'][treatment]['code'], historical['count_while']['code'])
            self.assertEqual(packet['expectations'][treatment]['message_contains'], historical['count_while']['message_contains'])
            # S-OWNER-016 deliberately adopts this active checked split plan;
            # the exact S015 forecast above is preserved, not relabeled.
            with self.subTest(treatment=treatment), \
                    self.checked(split.source(treatment, repo=ROOT), provider_source=provider) as (checked, graph):
                self.assertIsNone(checked.observation['providers']['step_reader']['stored'])
                self.assertNotIn('Step', checked.observation['owner_types'])
                self.assertEqual(checked.api('run')['functions']['run'], {
                    'parameters':[['limit','Count'],['mode','Mode']],
                    'result':{'Result':['Total','Code']}})
                self.core_admits(checked, graph)


    def test_active_split_adoption_does_not_derive_from_other_stored_provider(self):
        packet = json.loads((PACKET/'PRODUCER-DISCRIMINATOR.json').read_text())
        provider = producer.provider(repo=ROOT)
        with self.checked(producer.source('unrolled', repo=ROOT), provider_source=provider) as (checked, graph):
            active = checked.observation['providers'][packet['active_split']['source']]
            other = checked.observation['providers'][packet['other_stored']['source']]
            self.assertEqual(active['callee'], packet['active_split']['callee'])
            self.assertIsNone(active['stored'])
            self.assertEqual(other['callee'], packet['other_stored']['callee'])
            self.assertIsNotNone(other['stored'])
            self.assertEqual(other['stored']['type'], packet['other_stored']['stored_type'])
            self.assertEqual(other['stored']['copyable'], packet['other_stored']['copyable'])
            self.assertEqual(checked.functions['mapped_step']['result'], packet['other_stored']['source_result'])
            self.assertEqual(checked.functions['step_reader']['result'], packet['other_stored']['source_result'])
            for name, physical in packet['owner_types'].items():
                self.assertEqual(checked.observation['owner_types'][name], physical)
            self.assertEqual(checked.api('run')['functions']['run'], {
                'parameters':[['limit','Count'],['mode','Mode']],
                'result':{'Result':['Total','Code']}})
            self.core_admits(checked, graph)
        adoption = json.loads((ROOT/'surface/tests/resources/iteration-local-phases/ADOPTION.json').read_text())
        historical = adoption['historical']['producer']
        self.assertEqual(historical['revision'], 'cb9ef9315d02ce78caf85146a8fba3cb8ca1fdbd')
        for treatment in ('count','while'):
            self.assertEqual(packet['expectations'][treatment]['code'], historical['count_while']['code'])
            self.assertEqual(packet['expectations'][treatment]['message_contains'], historical['count_while']['message_contains'])
            with self.subTest(treatment=treatment), \
                    self.checked(producer.source(treatment, repo=ROOT), provider_source=provider) as (checked, graph):
                # Eligibility now comes from the active split transfer itself;
                # another producer's mapping remains neither cause nor proof.
                plans = checked.observation['providers']
                self.assertIsNone(plans['step_reader']['stored'])
                self.assertEqual(plans['mapped_step']['stored']['type'], packet['other_stored']['stored_type'])
                self.assertEqual(plans['mapped_step']['stored']['copyable'], packet['other_stored']['copyable'])
                for name, physical in packet['owner_types'].items():
                    self.assertEqual(checked.observation['owner_types'][name], physical)
                self.assertEqual(checked.api('run')['functions']['run'], {
                    'parameters':[['limit','Count'],['mode','Mode']],
                    'result':{'Result':['Total','Code']}})
                self.core_admits(checked, graph)


if __name__ == '__main__':
    unittest.main()
