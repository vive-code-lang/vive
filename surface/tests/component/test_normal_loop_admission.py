"""The proposed public loop slice retains old outputs and unsupported profiles."""
from copy import deepcopy
import importlib
from pathlib import Path
import tempfile
import unittest

from surface.compiler.failure_scopes import probe
from surface.compiler.frontend import Diagnostic,Emitter
from surface.compiler.modules import load
from surface.compiler.ownership import check_ownership
from surface.compiler.shared import emit_shared
from surface.tests.component.test_loop_failure_scopes import HERE,library,source
from surface.tools import context

closed=importlib.import_module('surface.tests.resources.failure-scope.loops.admission.closed')


class NormalLoopAdmission(unittest.TestCase):
    def test_bounded_normal_source_uses_checked_tail_sharing_and_truthful_authority(self):
        for policy in ('keep','replace'):
            with tempfile.TemporaryDirectory() as directory:
                path=Path(directory)/'reader.vive';text=source(policy);path.write_text(text)
                normal=load(path,library());private=probe(text,library(),source_name=path.name,
                    experimental_loops=True,terminal_sharing=True)
                report=normal.failure_scope_report
                self.assertTrue(report['public_admission']);self.assertFalse(report['experimental'])
                self.assertEqual(report['loop_profile'],'standalone-private-one-marked-owner-v1')
                self.assertFalse(report['terminal_sharing']['experimental'])
                self.assertEqual(report['terminal_sharing']['rewrites'],1)
                self.assertEqual(normal.api(),private.api());check_ownership(deepcopy(normal))
                for entry in ('run','early'):
                    self.assertEqual(Emitter(normal).program_export(entry),Emitter(private).program_export(entry))
                    self.assertEqual(emit_shared(normal,entry),emit_shared(private,entry))
                reply=context.inspect(path,'run',library=library())
                self.assertTrue(reply['public_admission']);self.assertFalse(reply['experimental'])
                self.assertIn('using '+policy,reply['functions']['run']['body'])
                self.assertEqual(reply['validation'],'surface-check-passed')

    def test_all_frozen_refusal_neighbors_reject_with_their_intended_diagnostic(self):
        import json
        manifest=json.loads((HERE/'admission/cases.json').read_text())
        for case in manifest['refusals']:
            with self.subTest(case=case['id']),tempfile.TemporaryDirectory() as directory:
                root=Path(directory);path=root/'input.vive';text,extra=closed.negative(case['id']);path.write_text(text)
                for name,body in extra.items():(root/name).write_text(body)
                with self.assertRaises(Diagnostic) as caught:load(path,library())
                self.assertEqual(caught.exception.code,case['code'],str(caught.exception))

    def test_existing_non_loop_scope_and_explicit_loops_keep_exact_products(self):
        from surface.tests.component.test_failure_scope_loader import library as choices,HERE as choice_dir
        texts=[((choice_dir/'client.vive.in').read_text().replace('@POLICY@','keep'),choices())]
        texts += [((HERE/('manual-'+policy+'.vive')).read_text(),library()) for policy in ('keep','replace')]
        for text,provider in texts:
            with tempfile.TemporaryDirectory() as directory:
                path=Path(directory)/'reader.vive';path.write_text(text)
                normal=load(path,provider);ordinary=load(path,provider,experimental_failure_scopes=True)
                self.assertEqual(Emitter(normal).program_export('run'),Emitter(ordinary).program_export('run'))
                self.assertEqual(emit_shared(normal,'run'),emit_shared(ordinary,'run'))


if __name__=='__main__':unittest.main()
