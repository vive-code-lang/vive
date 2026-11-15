"""Application outcomes remain ordinary values after both task results join."""
from pathlib import Path
import unittest

from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.model import ResultType
from surface.compiler.shared import emit_shared

PACKET = Path(__file__).resolve().parents[1] / 'concurrency/result-workers'


class ResultWorkers(unittest.TestCase):
    def setUp(self): self.source = (PACKET/'source.vive').read_text()

    def test_awaited_result_retains_application_contract(self):
        model = Checked(self.source)
        scope = model.functions['run'].body[-1]
        for binding in (scope.value.foreground, scope.value.background):
            self.assertEqual(binding.type.root().name, ResultType('Work','AppError'))
        self.assertEqual(model.api('run')['functions']['run']['result'], {'Result':['Wide','SpawnError']})
        self.assertEqual(model.api('run')['functions']['run']['effects'], ['spawn'])

    def test_both_emitters_allocate_two_vacant_result_words_per_worker(self):
        model = Checked(self.source)
        for emit in (lambda: Emitter(model).program_export('run'),lambda: emit_shared(model,'run')):
            core, _ = emit()
            workers=[line for line in core.splitlines() if line.startswith('private proc surface_task_')]
            self.assertEqual(len(workers),2)
            for header in workers:
                self.assertEqual(header.count('?:word'),2)
            line,=[line.strip() for line in core.splitlines() if line.strip().startswith('parallel ')]
            actuals=[v for arm in line.split(' -> ')[0].removeprefix('parallel ').split(' | ') for v in arm.split()[1:]]
            self.assertEqual(len(actuals),10)
            self.assertEqual(len(actuals),len(set(actuals)))

    def test_application_error_domain_is_not_the_launch_error_contract(self):
        source = self.source.replace('->Result[Wide,SpawnError] !{spawn}', '->Result[Wide,AppError] !{spawn}')
        with self.assertRaises(Diagnostic) as caught: Checked(source)
        self.assertEqual(caught.exception.code,'S_TYPE')

    def test_worker_result_binding_cannot_erase_the_tag(self):
        source = self.source.replace('foreground := left(', 'foreground:Work := left(')
        with self.assertRaises(Diagnostic) as caught: Checked(source)
        self.assertEqual(caught.exception.code,'S_TYPE')

    def test_postjoin_application_match_remains_exhaustive(self):
        source = self.source.replace('                    Err(code) => { return Ok(200+Wide(f)*10+Wide(code)+checked); }','')
        with self.assertRaises(Diagnostic) as caught: Checked(source)
        self.assertEqual(caught.exception.code,'S_MATCH')

    def test_scalar_and_result_workers_may_have_different_output_widths(self):
        prefix='''module mixed; domain N=0..15; domain Error=0..1; domain Launch=0..0;
scalar(n:N)->N {return n;}
fallible(n:N)->Result[N,Error] {if n==0 {return Err(0);} return Ok(n);}
'''
        for foreground,child,tail in (
            ('scalar(n)','fallible(n)','match background {Ok(v)=>{return Ok(foreground+v);} Err(e)=>{return Ok(foreground);}}'),
            ('fallible(n)','scalar(n)','match foreground {Ok(v)=>{return Ok(background+v);} Err(e)=>{return Ok(background);}}')):
            source=prefix+'pub run(n:N)->Result[N,Launch] !{spawn} {scope jobs {child := (spawn jobs {return '+child+';})?; foreground := '+foreground+'; background := await child; '+tail+'}}'
            model=Checked(source)
            for emit in (lambda: Emitter(model).program_export('run'),lambda: emit_shared(model,'run')):
                core,_=emit()
                headers=[line for line in core.splitlines() if line.startswith('private proc surface_task_')]
                self.assertEqual(sorted(line.count('?:word') for line in headers),[1,2])
