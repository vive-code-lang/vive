"""Loop custody and cleanup compose across module and helper calls."""
import importlib
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, load
from surface.tests.component import test_unchanged_scalar_match as previous
from surface.tests.component.test_failure_scope_experiment import exports, probe
from surface.tests.component.test_loop_failure_scopes import HERE,library,source
from surface.tools import context

closed=importlib.import_module('surface.tests.resources.failure-scope.loops.admission.closed')


class NormalLoopAdmission(unittest.TestCase):
    core_admits = previous.UnchangedScalarMatch.core_admits

    def test_normal_loop_uses_checked_tail_sharing(self):
        for policy in ('keep','replace'):
            with tempfile.TemporaryDirectory() as directory:
                path=Path(directory)/'reader.vive';text=source(policy);path.write_text(text)
                normal=load(path,library());private=probe(text,library(),source_name=path.name,
                    experimental_loops=True,terminal_sharing=True)
                report=normal.observation['failure_scope_report']
                self.assertTrue(report['public_admission']);self.assertFalse(report['experimental'])
                self.assertTrue(report['loop_scope'] and report['ownership_checked'])
                self.assertFalse(report['terminal_sharing']['experimental'])
                self.assertEqual(report['terminal_sharing']['rewrites'],1)
                self.assertEqual(normal.api(),private.api())
                for entry in ('run','early'):
                    self.assertEqual(exports(normal, entry), exports(private, entry))
                reply=context.inspect(path,'run',library=library())
                self.assertTrue(reply['public_admission']);self.assertFalse(reply['experimental'])
                self.assertIn('using '+policy,reply['functions']['run']['body'])
                self.assertEqual(reply['validation'],'surface-check-passed')

    def test_imported_loops_and_retained_parents_preserve_cleanup(self):
        admitted = {'incoming-owner', 'root-import-with-marker-loop', 'imported-marker-loop', 'nested-propagation'}
        cases = json.loads((HERE / 'admission/cases.json').read_text())['refusals']
        for case in cases:
            name = case['id']
            with self.subTest(case=name), tempfile.TemporaryDirectory() as directory:
                root = Path(directory).resolve()
                path = root / 'input.vive'
                text, extra = closed.negative(name)
                entry = 'run'
                if name == 'imported-marker-loop':
                    text += '\npub run = w.run();'
                if name == 'incoming-owner':
                    entry = 'start'
                    text += '''
pub start(limit:Count, mode:Mode, value:Byte)->Result[Total,Code] {
  using keep parent:=open_reader();
  n:=run(parent,limit,mode,value)?;
  done:=close_reader(parent)?;
  return Ok(n);
}
'''
                path.write_text(text)
                for file, body in extra.items():
                    (root / file).write_text(body)
                if name in admitted:
                    provider = library()
                    provider.options['outputDirectory'] = str(root)
                    for core, _ in exports(load(path, provider), entry):
                        lowered = root / 'loop.vive'
                        lowered.write_text(core)
                        self.core_admits(lowered)
                else:
                    with self.assertRaises(Diagnostic) as caught:
                        load(path, library())
                    code = 'S_NAME' if name == 'marker-inside-loop' else 'S_RESOURCE'
                    self.assertEqual(caught.exception.code, code, str(caught.exception))

    def test_existing_non_loop_scope_and_explicit_loops_keep_exact_products(self):
        from surface.tests.component.test_failure_scope_loader import library as choices,HERE as choice_dir
        texts=[((choice_dir/'client.vive.in').read_text().replace('@POLICY@','keep'),choices())]
        texts += [((HERE/('manual-'+policy+'.vive')).read_text(),library()) for policy in ('keep','replace')]
        for text,provider in texts:
            with tempfile.TemporaryDirectory() as directory:
                path=Path(directory)/'reader.vive';path.write_text(text)
                normal=load(path,provider);ordinary=load(path,provider,experimental_failure_scopes=True)
                self.assertEqual(exports(normal, 'run'), exports(ordinary, 'run'))


if __name__=='__main__':unittest.main()
