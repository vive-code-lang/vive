"""Bounded child-scope Source checks; real dispatch observations run separately."""
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, bind_inputs, check, declarations, export, request
from surface.tests.task_dispatch import dispatch_arms, worker_headers

PACKET = Path(__file__).resolve().parents[1] / 'concurrency/scalar-pair'


class ScalarTasks(unittest.TestCase):
    def setUp(self):
        self.source = (PACKET/'source.vive').read_text()

    def test_frozen_and_ordered_sources_have_declared_spawn_api(self):
        for file in ('source.vive','ordered.vive'):
            with self.subTest(file=file):
                source = (PACKET/file).read_text()
                model = check(source)
                self.assertEqual(model.api('run')['functions']['run']['effects'], ['spawn'])
                self.assertEqual(set(model.functions['run']['calls']), {'left', 'right'})
                self.assertEqual(declarations(source)['run']['body']['statements'][0]['kind'], 'scope')

    def test_both_call_modes_use_real_workers_and_distinct_capture_slots(self):
        model = check(self.source)
        for calls in ('inline', 'shared'):
            core, mapping = export(model, 'run', calls=calls)
            actuals = [arg for arm in dispatch_arms(core) for arg in arm[1:]]
            self.assertEqual(len(actuals),6)
            self.assertEqual(len(actuals),len(set(actuals)))
            locals_ = {slot.split(':')[0].rstrip('?') for line in core.splitlines()
                       if line.strip().startswith('locals ') for slot in line.split()[1:]}
            self.assertTrue(set(actuals) <= locals_)
            self.assertEqual(len(set(worker_headers(core))),2)
            scope_line = next(i for i, line in enumerate(self.source.splitlines(), 1) if 'scope jobs' in line)
            parallel, = (row for row in mapping if core.splitlines()[row['core_line'] - 1].strip().startswith('parallel '))
            self.assertEqual(parallel['line'], scope_line)

    def test_missing_public_authority_rejects(self):
        with self.assertRaises(Diagnostic) as caught: check(self.source.replace(' !{spawn}',''))
        self.assertEqual(caught.exception.code,'S_EFFECT')

    def test_live_observation_cannot_skip_or_duplicate_await(self):
        for source in (self.source.replace('background := await child;', 'background := foreground;'),
                       self.source.replace('return Ok(foreground+background);', 'again := await child; return Ok(foreground+background);')):
            with self.subTest(source=source), self.assertRaises(Diagnostic): check(source)

    def test_effectful_worker_contract_is_not_pure_by_optimization(self):
        source = self.source.replace('right(m:Wide,seed:Wide)->Wide {','right(m:Wide,seed:Wide)->Wide !{spawn} {')
        with self.assertRaises(Diagnostic): check(source)

    def test_literals_are_materialized_per_occurrence(self):
        source=self.source.replace('right(m,seed)','right(1,1)').replace('left(n,seed)','left(1,1)')
        model=check(source)
        core,_=export(model, 'run')
        actuals = [arg for arm in dispatch_arms(core) for arg in arm[1:]]
        self.assertEqual(len(actuals),len(set(actuals)))

    def test_spawn_and_await_outside_scope_are_never_ignored(self):
        for body, code in (('return await child;', 'S_RESULT'), ('job := (spawn jobs { return right(0,0); })?; return Ok(0);', 'S_RESULT')):
            source=self.source[:self.source.index('pub run(')]+'pub run()->Result[Wide,SpawnError] !{spawn} {'+body+'}'
            with self.subTest(body=body), self.assertRaises(Diagnostic) as caught:
                check(source)
            self.assertEqual(caught.exception.code,code)

    def test_scalar_setup_precedes_the_terminal_scope(self):
        source = self.source.replace('    scope jobs {', '    before := seed;\n    scope jobs {')
        model = check(source)
        body = declarations(source)['run']['body']['statements']
        self.assertEqual([node['kind'] for node in body], ['bind', 'scope'])
        self.assertEqual(model.functions['run']['effects'], ['spawn'])

    def test_scalar_entry_can_call_private_task_scope(self):
        source = self.source.replace('pub run(', 'launch(') + """
pub entry(n:Wide,m:Wide,seed:Wide)->Wide !{spawn} {
    match launch(n,m,seed) {
        Ok(v) => { return v; }
        Err(e) => { return 0; }
    }
}
"""
        model = check(source)
        program, mapping = bind_inputs(model, 'entry', [2,1,3])
        self.assertIn('parallel ', program)
        self.assertEqual(len(set(worker_headers(program))),2)
        self.assertTrue(mapping)
        actual = request('run', **model.fields, entry='entry', inputs=[2, 1, 3])['observation']
        self.assertEqual(actual, {'status': 'ok', 'value': 10})
