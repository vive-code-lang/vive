"""Bounded child-scope Source checks; real dispatch observations run separately."""
import json
from pathlib import Path
import re
import unittest

from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.shared import emit_shared

PACKET = Path(__file__).resolve().parents[1] / 'concurrency/scalar-pair'


class ScalarTasks(unittest.TestCase):
    def setUp(self):
        self.source = (PACKET/'source.vive').read_text()

    def test_frozen_and_ordered_sources_have_declared_spawn_api(self):
        for file in ('source.vive','ordered.vive'):
            with self.subTest(file=file):
                model = Checked((PACKET/file).read_text())
                self.assertEqual(model.api('run')['functions']['run']['effects'], ['spawn'])
                self.assertEqual(model.functions['run'].body[0].kind, 'scalar_task')
                self.assertTrue(model._ownership_validated)

    def test_both_call_modes_use_real_workers_and_distinct_capture_slots(self):
        model = Checked(self.source)
        for emit in (lambda: Emitter(model).program_export('run'),lambda: emit_shared(model,'run')):
            core, mapping = emit()
            dispatch, = [line.strip() for line in core.splitlines() if line.strip().startswith('parallel ')]
            arms = dispatch.split(' -> ')[0].removeprefix('parallel ').split(' | ')
            actuals = [arg for arm in arms for arg in arm.split()[1:]]
            self.assertEqual(len(actuals),6)
            self.assertEqual(len(actuals),len(set(actuals)))
            self.assertTrue(all(re.fullmatch(r'v\d+',arg) for arg in actuals))
            self.assertEqual(sum(line.startswith('private proc surface_task_') for line in core.splitlines()),2)
            self.assertTrue(mapping)

    def test_missing_public_authority_rejects(self):
        with self.assertRaises(Diagnostic) as caught: Checked(self.source.replace(' !{spawn}',''))
        self.assertEqual(caught.exception.code,'S_EFFECT')

    def test_live_observation_cannot_skip_or_duplicate_await(self):
        for source in (self.source.replace('background := await child;', 'background := foreground;'),
                       self.source.replace('return Ok(foreground+background);', 'again := await child; return Ok(foreground+background);')):
            with self.subTest(source=source), self.assertRaises(Diagnostic): Checked(source)

    def test_effectful_worker_contract_is_not_pure_by_optimization(self):
        source = self.source.replace('right(m:Wide,seed:Wide)->Wide {','right(m:Wide,seed:Wide)->Wide !{spawn} {')
        with self.assertRaises(Diagnostic): Checked(source)

    def test_literals_are_materialized_per_occurrence(self):
        source=self.source.replace('right(m,seed)','right(1,1)').replace('left(n,seed)','left(1,1)')
        model=Checked(source)
        core,_=Emitter(model).program_export('run')
        line,=[s.strip() for s in core.splitlines() if s.strip().startswith('parallel ')]
        actuals=[v for arm in line.split(' -> ')[0].removeprefix('parallel ').split(' | ') for v in arm.split()[1:]]
        self.assertEqual(len(actuals),len(set(actuals)))

    def test_spawn_and_await_outside_scope_are_never_ignored(self):
        for body, code in (('return await child;', 'S_RESULT'), ('job := (spawn jobs { return right(0,0); })?; return Ok(0);', 'S_RESULT')):
            source=self.source[:self.source.index('pub run(')]+'pub run()->Result[Wide,SpawnError] !{spawn} {'+body+'}'
            with self.subTest(body=body), self.assertRaises(Diagnostic) as caught:
                Checked(source)
            self.assertEqual(caught.exception.code,code)

    def test_scope_must_not_hide_preexisting_work(self):
        source = self.source.replace('    scope jobs {', '    before := seed;\n    scope jobs {')
        with self.assertRaises(Diagnostic) as caught:
            Checked(source)
        self.assertEqual(caught.exception.code, 'S_SCOPE')

    def test_scalar_entry_can_call_private_task_scope(self):
        source = self.source.replace('pub run(', 'launch(') + """
pub entry(n:Wide,m:Wide,seed:Wide)->Wide !{spawn} {
    match launch(n,m,seed) {
        Ok(v) => { return v; }
        Err(e) => { return 0; }
    }
}
"""
        model = Checked(source)
        program, mapping = Emitter(model).program('entry', [2,1,3])
        self.assertIn('parallel surface_task_', program)
        self.assertEqual(program.count('private proc surface_task_'),2)
        self.assertTrue(mapping)
