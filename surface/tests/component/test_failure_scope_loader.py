"""Normal and research loader routes retain the same checked source semantics."""
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, load, request
from surface.tools import context
from surface.tools.authored_source import Graph
from surface.tests.fixtures.failure_scopes import HERE, PROVIDER, exports, library, probe


class FailureScopeLoader(unittest.TestCase):
    def write(self, directory, source=None):
        path=Path(directory)/'client.vive'
        path.write_text(source if source is not None else (HERE/'client.vive.in').read_text())
        return path

    def test_keep_validates_a_distinct_finalizer_error(self):
        source = """module terminal;
        domain Number = 0..10;
        domain Code = 0..3;
        domain Cleanup = 7..9;
        resource Box using close;
        open(n:Number) -> Result[Box,Code] = make_box;
        close(take box:Box) -> Result[Code,Cleanup] = close_box;
        pub run(n:Number) -> Result[Code,Code] {
            using keep box := open(n);
            return Err(3);
        }"""
        with tempfile.TemporaryDirectory() as directory:
            provider = Path(directory) / "provider.vive"
            provider.write_text("""resource Box number:word
fn make_box(val n:word) -> box:Box ! code:word
  return Box(n)
fn close_box(take box:Box) -> done:word ! code:word
  unpack box n
  fail n
""")
            options = dict(path=self.write(directory, source), provider=provider)
            valid = request("run", **options, entry="run", inputs=[8])
            self.assertEqual(valid["observation"], {"status": "ok", "value": {"tag": "Err", "payload": [3]}})
            invalid = request("run", **options, entry="run", inputs=[10])
            self.assertEqual(invalid["observation"], {"status": "trap"})
            for edit, remedy in (
                (source.replace("using keep", "using replace"), "using keep"),
                (source.replace("Result[Box,Code]", "Result[Box,Cleanup]"), "match"),
            ):
                with self.assertRaises(Diagnostic) as caught:
                    request("check", **options, source=edit)
                self.assertEqual(caught.exception.code, "S_SCOPE")
                for detail in ("Cleanup", "Code", remedy):
                    self.assertIn(detail, caught.exception.message)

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
                self.assertTrue(value.observation['failure_scope_report']['ownership_checked'])
                self.assertFalse(value.observation['failure_scope_report']['public_admission'])
                self.assertEqual(exports(value, 'run'), exports(direct, 'run'))
                normal=load(path,lib)
                self.assertTrue(normal.observation['failure_scope_report']['public_admission'])
                self.assertFalse(normal.observation['failure_scope_report']['experimental'])
                self.assertEqual(normal.api('run'),value.api('run'))
                self.assertEqual(exports(normal, 'run'), exports(value, 'run'))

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
                expected={'mixed-private-operation':'S_OPERATION', 'public-resource-marker':'S_RESOURCE'}.get(
                    defect, 'S_VISIBILITY')
                self.assertEqual(caught.exception.code,expected)
                self.assertEqual(caught.exception.token.source,'worker.vive' if defect=='imported-marker-body' else path.name)

    def test_source_drift_refuses_and_override_is_only_prospective(self):
        with tempfile.TemporaryDirectory() as directory:
            path=self.write(directory);lib=library();source=path.read_text()
            graph=Graph(path, path.read_bytes())
            changed=source.replace('using replace','using keep');path.write_text(changed)
            with self.assertRaises(Diagnostic) as caught:graph.selection('run',lib)
            self.assertEqual(caught.exception.code,'S_STALE')
            path.write_text(source)
            checked=load(path,lib,source=changed,experimental_failure_scopes=True)
            self.assertEqual(checked.observation['failure_scope_report']['marked_owners'], 2)
            self.assertEqual(path.read_text(), source)
            self.assertEqual(exports(checked, 'run'), exports(probe(changed, lib, source_name=path.name), 'run'))

    def test_unmarked_program_is_not_relabelled_by_the_internal_flag(self):
        with tempfile.TemporaryDirectory() as directory:
            path=self.write(directory,(PROVIDER.parent/'client.vive').read_text());lib=library()
            old=load(path,lib);new=load(path,lib,experimental_failure_scopes=True)
            self.assertNotIn('failure_scope_report', new.observation)
            self.assertEqual(old.api(),new.api())
            self.assertEqual(exports(old, 'run'), exports(new, 'run'))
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
