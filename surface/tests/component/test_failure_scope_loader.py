"""Normal and research loader routes retain the same checked source semantics."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.frontend import Diagnostic, Emitter, Token
from surface.compiler.modules import Graph, load
from surface.compiler.shared import emit_shared
from surface.compiler.failure_scopes import probe
from surface.tools import context, edit
from surface.tests.component.test_failure_scope_experiment import HERE, PROVIDER, candidate, library


class FailureScopeLoader(unittest.TestCase):
    def write(self, directory, source=None):
        path=Path(directory)/'client.vive'
        path.write_text(source if source is not None else (HERE/'client.vive.in').read_text())
        return path

    def test_standalone_loader_retains_api_and_both_checked_lowerings(self):
        import importlib
        runner=importlib.import_module('surface.tests.resources.failure-scope.check')
        _,base=runner.corpus();_,extra=runner.admission_corpus()
        for name,case in {**base,**extra}.items():
            if case['admission']!='admit':continue
            with self.subTest(case=name),tempfile.TemporaryDirectory() as directory:
                from scripts.spec_grammar import Grammar
                Grammar((HERE.parents[2]/'spec/grammar.ebnf').read_text()).accepts(case['source'])
                path=self.write(directory,case['source']);lib=library()
                value=load(path,lib,experimental_failure_scopes=True)
                direct=probe(path.read_text(),lib,source_name=path.name)
                self.assertEqual(value.api('run'),direct.api('run'))
                self.assertEqual(value.api('run')['functions'],{'run':{
                    'parameters':[['a','Arm'],['b','Arm'],['x','Value'],['y','Value'],['flow','Flow']],
                    'result':{'Result':['Total','Code']}}})
                self.assertNotIn('resources',value.api('run'))
                self.assertTrue(value.failure_scope_report['ordinary_custody_rechecked'])
                self.assertFalse(value.failure_scope_report['public_admission'])
                self.assertEqual(Emitter(value).program_export('run'),Emitter(direct).program_export('run'))
                self.assertEqual(emit_shared(value,'run'),emit_shared(direct,'run'))
                normal=load(path,lib)
                self.assertTrue(normal.failure_scope_report['public_admission'])
                self.assertFalse(normal.failure_scope_report['experimental'])
                self.assertEqual(normal.api('run'),value.api('run'))
                self.assertEqual(emit_shared(normal,'run'),emit_shared(value,'run'))

    def test_context_keeps_authored_body_and_closes_provider_contracts(self):
        with tempfile.TemporaryDirectory() as directory:
            path=self.write(directory);lib=library()
            result=context.inspect(path,'run',library=lib,experimental_failure_scopes=True)
            self.assertIn('using replace first',result['functions']['run']['body'])
            self.assertEqual(set(result['functions']),{'run','make_choice','take_choice','close_choice','fail_work'})
            self.assertEqual(result['resources'],{'HeldChoice':{'trap_finalizer':'close_choice'}})
            self.assertEqual(result['domains']['Code'],[0,4])
            self.assertTrue(result['experimental']);self.assertFalse(result['public_admission'])
            source=context.inspect(path,'run',library=lib,output_format='source',experimental_failure_scopes=True)
            self.assertEqual(source['files'],{'client.vive':path.read_text()})
            self.assertEqual(source['revision'],result['revision'])
            with patch('surface.tools.context.body_span',side_effect=AssertionError('unexpected reparse')):
                again=context.inspect(path,'run',library=lib,experimental_failure_scopes=True)
                self.assertEqual(again,result)
            normal=context.inspect(path,'run',library=lib)
            self.assertEqual(normal,{**result,'experimental':False,'public_admission':True})

    def test_body_policy_changes_revision_without_falsely_changing_closed_api(self):
        with tempfile.TemporaryDirectory() as directory:
            path=self.write(directory);lib=library()
            first=load(path,lib,experimental_failure_scopes=True).api('run')
            before=context.inspect(path,'run',library=lib,experimental_failure_scopes=True)
            path.write_text(path.read_text().replace('using replace','using keep'))
            after=context.inspect(path,'run',library=lib,experimental_failure_scopes=True)
            self.assertNotEqual(before['revision'],after['revision'])
            self.assertEqual(first,load(path,lib,experimental_failure_scopes=True).api('run'))

    def test_imported_visibility_and_public_resource_operation_misuses_refuse(self):
        original=(HERE/'client.vive.in').read_text()
        for defect in ('imported-marker-body','root-marker-with-import','public-resource-marker','mixed-private-operation'):
            with self.subTest(defect=defect),tempfile.TemporaryDirectory() as directory:
                path=self.write(directory)
                if defect=='imported-marker-body':
                    path.write_text('module client; import worker as w; pub run()->Bool { return true; }')
                    (Path(directory)/'worker.vive').write_text(original.replace('module failure_scope_candidate;','module worker;'))
                elif defect=='root-marker-with-import':
                    path.write_text(original.replace('module failure_scope_candidate;',
                        'module failure_scope_candidate; import leaf as q;'))
                    (Path(directory)/'leaf.vive').write_text('module leaf; pub ping()->Bool { return true; }')
                elif defect=='public-resource-marker':
                    path.write_text(original.replace('resource HeldChoice','pub resource HeldChoice'))
                else:
                    path.write_text(original+'\nfinish = core.fixture_choice();\n')
                with self.assertRaises(Diagnostic) as caught:load(path,library())
                # Once module admission is available, private public-signature
                # domains reach the existing module visibility check.
                expected='S_VISIBILITY' if defect in ('imported-marker-body','root-marker-with-import') else 'S_SCOPE'
                self.assertEqual(caught.exception.code,expected)
                self.assertEqual(caught.exception.token.source,'worker.vive' if defect=='imported-marker-body' else path.name)

    def test_source_drift_refuses_and_override_is_only_prospective(self):
        with tempfile.TemporaryDirectory() as directory:
            path=self.write(directory);lib=library();source=path.read_text()
            graph=Graph(path)
            root=graph.read(graph.entry,Token('',1,1,path.name))
            changed=source.replace('using replace','using keep');path.write_text(changed)
            with self.assertRaises(Diagnostic) as caught:graph.check(root,lib)
            self.assertEqual(caught.exception.code,'S_STALE')
            path.write_text(source)
            checked=load(path,lib,source=changed,experimental_failure_scopes=True)
            self.assertEqual(checked.source,changed);self.assertEqual(path.read_text(),source)

    def test_unmarked_program_is_not_relabelled_by_the_internal_flag(self):
        with tempfile.TemporaryDirectory() as directory:
            path=self.write(directory,(PROVIDER.parent/'client.vive').read_text());lib=library()
            old=load(path,lib);new=load(path,lib,experimental_failure_scopes=True)
            self.assertFalse(hasattr(new,'failure_scope_report'))
            self.assertEqual(old.api(),new.api())
            self.assertEqual(Emitter(old).program_export('run'),Emitter(new).program_export('run'))
            self.assertEqual(context.inspect(path,'run',library=lib),
                context.inspect(path,'run',library=lib,experimental_failure_scopes=True))

    def test_unused_imported_private_marker_is_checked_between_explicit_snapshots(self):
        with tempfile.TemporaryDirectory() as directory:
            path=self.write(directory,'module client; import worker as w; pub run()->Bool { return true; }')
            leaf=Path(directory)/'worker.vive';lib=library()
            ordinary=(PROVIDER.parent/'client.vive').read_text().replace('pub run(','run(')
            ordinary='module worker;'+ordinary.split(';',1)[1]
            leaf.write_text(ordinary)
            before=context.inspect(path,'run',library=lib,experimental_failure_scopes=True)
            marked=(HERE/'client.vive.in').read_text().replace(
                'module failure_scope_candidate;','module worker;').replace('pub run(','run(')
            leaf.write_text(marked)
            after=context.inspect(path,'run',library=lib,experimental_failure_scopes=True)
            self.assertTrue(after['public_admission']);self.assertFalse(after['experimental'])
            self.assertNotEqual(before['revision'],after['revision'])
            leaf.write_text(ordinary)
            self.assertEqual(before,context.inspect(path,'run',library=lib,experimental_failure_scopes=True))
