"""Application outcomes remain ordinary values after both task results join."""
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, check, declarations, export, request
from surface.tests.task_dispatch import dispatch_arms, worker_headers

PACKET = Path(__file__).resolve().parents[1] / 'concurrency/result-workers'


class ResultWorkers(unittest.TestCase):
    def setUp(self): self.source = (PACKET/'source.vive').read_text()

    def test_awaited_result_retains_application_contract(self):
        model = check(self.source)
        # Observe the checked uses on both sides of the join, including the awaited value.
        run = declarations(self.source)['run']['body']['statements'][0]
        match = run['body'][4]
        values = [match['value']] + [arm['body'][0]['value'] for arm in match['arms']]
        facts = request('inspect', **model.fields, observations=True)['functions']['run']['expressions']
        types = {(e['line'], e['column']): e['type'] for e in facts}
        for value in values:
            site = value['site']
            self.assertEqual(types[site['line'], site['column']], {'Result': ['Work', 'AppError']})
        self.assertEqual(model.api('run')['functions']['run']['result'], {'Result':['Wide','SpawnError']})
        self.assertEqual(model.api('run')['functions']['run']['effects'], ['spawn'])

    def test_both_emitters_allocate_two_vacant_result_words_per_worker(self):
        model = check(self.source)
        for calls in ('inline', 'shared'):
            core, _ = export(model, 'run', calls=calls)
            workers=worker_headers(core)
            self.assertEqual(len(workers),2)
            for header in workers:
                self.assertEqual(header.count('?:word'),2)
            actuals = [arg for arm in dispatch_arms(core) for arg in arm[1:]]
            self.assertEqual(len(actuals),10)
            self.assertEqual(len(actuals),len(set(actuals)))

    def test_application_error_domain_is_not_the_launch_error_contract(self):
        source = self.source.replace('->Result[Wide,SpawnError] !{spawn}', '->Result[Wide,AppError] !{spawn}')
        with self.assertRaises(Diagnostic) as caught: check(source)
        self.assertEqual(caught.exception.code,'S_TYPE')

    def test_worker_result_binding_cannot_erase_the_tag(self):
        source = self.source.replace('foreground := left(', 'foreground:Work := left(')
        with self.assertRaises(Diagnostic) as caught: check(source)
        self.assertEqual(caught.exception.code,'S_TYPE')

    def test_postjoin_application_match_remains_exhaustive(self):
        source = self.source.replace('                    Err(code) => { return Ok(200+Wide(f)*10+Wide(code)+checked); }','')
        with self.assertRaises(Diagnostic) as caught: check(source)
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
            model=check(source)
            for calls in ('inline', 'shared'):
                core, _ = export(model, 'run', calls=calls)
                headers=worker_headers(core)
                self.assertEqual(sorted(line.count('?:word') for line in headers),[1,2])
