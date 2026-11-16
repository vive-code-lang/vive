"""Same-snapshot context facts; no behavior or physical completion summary."""
from copy import deepcopy
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

from surface.tools import context, edit, provider_snapshot, resource_edit
from surface.tests.component.test_resource_edits import interface

HERE = Path(__file__).resolve().parents[1]/'editing/provider-snapshot/fixtures'


class ProviderEditContext(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(); self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name).resolve()
        for source in HERE.glob('*.vive'): shutil.copyfile(source, self.root/source.name)
        self.path, self.provider = self.root/'client.vive', self.root/'provider.vive'
        def capture(path, **_):
            return provider_snapshot.decode(path, dict(version=1, entry=str(self.provider),
                sources=[[str(self.root/name), (self.root/name).read_text()] for name in
                         ('provider.vive', 'number.vive', 'unused.vive')], interface=deepcopy(interface())))
        mocked = patch.object(provider_snapshot, 'capture', side_effect=capture)
        self.capture = mocked.start(); self.addCleanup(mocked.stop)

    def inspect(self, entry='choose', **kwargs):
        return resource_edit.inspect(self.path, entry, self.provider, **kwargs)

    def test_default_reply_and_snapshot_query_count_stay_unchanged(self):
        before = self.inspect(); calls = self.capture.call_count
        selected = self.inspect(include_context=True)
        self.assertEqual(self.capture.call_count-calls, 2)
        self.assertNotIn('context', before)
        self.assertEqual({k:v for k,v in selected.items() if k not in ('context', 'context_status')}, before)

    def test_selected_signature_domains_callers_and_omissions_are_explicit(self):
        result = self.inspect(include_context=True); selected = result['context']
        self.assertEqual(result['context_status'], 'checked-signatures')
        self.assertEqual(selected['domains']['Seed'], [0,9])
        self.assertEqual(selected['functions']['choose']['parameters'], [['seed','Seed']])
        self.assertEqual(selected['functions']['choose']['result'], 'Seed')
        self.assertEqual(selected['functions']['choose']['body'], result['body'])
        self.assertIn('run', selected['callers']); self.assertGreater(selected['omitted_functions'], 0)
        self.assertEqual(selected['boundaries']['signatures'], 'not behavior summaries')
        self.assertEqual(selected['boundaries']['custody'], 'no flow-sensitive obligation map')
        self.assertEqual(selected['boundaries']['core_admission'], 'not-run')
        self.assertIn('enclosing combined source revision', selected['boundaries']['revision'])

    def test_implicit_failure_finalizer_and_take_contract_remain_visible(self):
        before = self.inspect('run')
        resource_edit.apply(self.path, 'run', before['revision'],
            '{ using keep owner := acquire(seed); return Err(1); }', self.provider)
        selected = self.inspect('run', include_context=True)['context']
        self.assertEqual(selected['resources']['Ticket']['trap_finalizer'], 'close_ticket')
        self.assertEqual(selected['functions']['close_ticket']['parameters'], [['owner','Ticket','take']])
        self.assertEqual(selected['functions']['close_ticket']['body'], 'Core binding')

    def test_semantic_error_cannot_return_checked_context(self):
        self.path.write_text(self.path.read_text().replace('return seed;', 'return missing;'))
        result = self.inspect(include_context=True)
        self.assertEqual(result['validation'], 'surface-check-failed')
        self.assertEqual(result['context_status'], 'unavailable-surface-check-failed')
        self.assertNotIn('context', result); self.assertIn('diagnostic', result)

    def test_body_local_conversion_domain_is_part_of_context(self):
        before = self.inspect('run')
        resource_edit.apply(self.path, 'run', before['revision'],
            '{ using keep owner := acquire(seed); if seed == 5 { invalid := Done(seed); } '
            'done := close_ticket(owner)?; return Ok(seed); }', self.provider)
        selected = self.inspect('run', include_context=True)['context']
        self.assertEqual(selected['domains']['Done'], [0,0])
        self.assertIn('Done(seed)', selected['functions']['run']['body'])
        self.assertEqual(selected['functions']['close_ticket']['body'], 'Core binding')

    def test_imported_signatures_omit_behavior_and_unrelated_module(self):
        for file in (HERE.parent/'modules').glob('*.vive'): shutil.copyfile(file, self.root/file.name)
        result = self.inspect(include_context=True); selected = result['context']
        imported = [record for record in selected['functions'].values() if record.get('source') == 'units.vive']
        self.assertEqual(len(imported), 1)
        # Nominal contracts retain defining-module identity, not import aliases.
        self.assertEqual(imported[0]['parameters'], [['n','units.Digit']])
        self.assertTrue(imported[0]['body'].startswith('omitted;'))
        self.assertNotIn('return step(n)', str(selected))
        self.assertFalse(any('Spare' in name for name in selected['domains']))
        dependency = self.root/'extra.vive'; dependency.write_text(dependency.read_text()+'// unused edit\n')
        self.assertNotEqual(result['revision'], self.inspect(include_context=True)['revision'])

    def test_source_change_after_context_is_still_refused(self):
        select = edit.Graph.selection
        def mutate(graph, *args, **kwargs):
            selected = select(graph, *args, **kwargs)
            path = self.root/'unused.vive'; path.write_bytes(path.read_bytes()+b'\n# external edit\n')
            return selected
        with patch.object(edit.Graph, 'selection', mutate):
            with self.assertRaises(edit.EditError) as error: self.inspect(include_context=True)
        self.assertEqual(error.exception.code, 'E_STALE')


if __name__ == '__main__': unittest.main()
