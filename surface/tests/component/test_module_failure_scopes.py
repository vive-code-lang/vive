"""Opt-in linked scope expansion preserves ordinary module/custody boundaries."""
import importlib
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler import failure_scopes
from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared
from surface.tests.component.test_failure_scope_experiment import interface, library

fixtures = importlib.import_module('surface.tests.resources.failure-scope.modules.fixtures')


class ModuleFailureScopes(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(); self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name); self.entry = fixtures.write(self.root)

    def load(self, **kwargs):
        return load(self.entry, library(), experimental_module_failure_scopes=True, **kwargs)

    def refusal(self, code, **kwargs):
        with self.assertRaises(Diagnostic) as caught: self.load(**kwargs)
        self.assertEqual(caught.exception.code, code, str(caught.exception))
        return caught.exception

    def test_both_policies_link_private_finalizers_and_emit_with_origins(self):
        for policy in ('replace', 'keep'):
            fixtures.write(self.root, policy); checked = self.load()
            report = checked.failure_scope_report
            self.assertTrue(report['experimental'] and report['module_scope'])
            self.assertFalse(report['public_admission'])
            self.assertTrue(report['ordinary_custody_rechecked'])
            self.assertEqual(report['marked_owners'], 4)
            for module in ('worker', 'mirror'):
                self.assertEqual(checked.resources[module+'.HeldChoice'].text, module+'.close_choice')
                self.assertEqual(checked.externals[module+'.close_choice'].nominal, module+'.HeldChoice')
                names = {b.name for b in checked.functions[module+'.run'].bindings}
                self.assertTrue(names.isdisjoint({'__vive_scope_0', '__vive_scope_1'}))
            self.assertNotIn('resources', checked.api('run'))
            self.assertEqual(checked.api('run')['functions']['run']['result'], {'Result':['worker.Total','worker.Code']})
            for entry in ('run', 'mirrored'):
                for emitter in (lambda c: Emitter(c).program_export(entry), lambda c: emit_shared(c, entry)):
                    core, mapping = emitter(checked)
                    self.assertIn('call close_choice ', core)
                    self.assertNotIn('call worker.close_choice ', core)
                    self.assertTrue(any(row.get('source') in ('worker.vive','mirror.vive') for row in mapping))

    def test_normal_module_admission_reuses_the_internal_checker_and_emitter(self):
        internal=self.load()
        for options in ({}, {'experimental_failure_scopes':True}):
            with self.subTest(options=options):
                normal=load(self.entry, library(), **options)
                self.assertTrue(normal.failure_scope_report['public_admission'])
                self.assertFalse(normal.failure_scope_report['experimental'])
                self.assertEqual(normal.api(),internal.api())
                self.assertEqual(Emitter(normal).program_export('run'),Emitter(internal).program_export('run'))
                self.assertEqual(emit_shared(normal,'run'),emit_shared(internal,'run'))

    def test_privacy_nominality_mixed_policy_and_unused_invalid_body_refuse(self):
        cases = [
            ('public-resource', 'worker.vive', 'resource HeldChoice', 'pub resource HeldChoice', 'S_SCOPE'),
            ('private-call', 'entry.vive', 'w.run(a,b,x,y,flow)', 'w.make_choice(a,x,3)', 'S_VISIBILITY'),
            ('nominal-result', 'entry.vive', 'Result[w.Total,w.Code]', 'Result[m.Total,m.Code]', 'S_TYPE'),
            ('mixed-policy', 'worker.vive', 'using replace second', 'using keep second', 'S_SCOPE'),
            ('unused-invalid', 'mirror.vive', 'return Ok(Total(left)*257+Total(right));', 'return Ok(missing);', 'S_NAME'),
        ]
        for label, name, old, new, code in cases:
            with self.subTest(case=label):
                fixtures.write(self.root); target=self.root/name
                self.assertIn(old, target.read_text()); target.write_text(target.read_text().replace(old,new))
                self.refusal(code)

    def test_retained_refusal_and_incoming_owner_do_not_gain_cleanup(self):
        data=interface(); next(p for p in data['procedures'] if p['name']=='close_choice')['formals'][0]['err']=True
        with self.assertRaises(Diagnostic) as caught:
            load(self.entry, library(data), experimental_module_failure_scopes=True)
        self.assertEqual(caught.exception.code, 'S_LIBRARY')
        target=self.root/'worker.vive'
        target.write_text(target.read_text()+'''
extra(edit parent:HeldChoice,a:Arm,x:Value)->Result[Total,Code] {
  using replace first := make_choice(a,x,3);
  done := close_choice(first)?;
  return Ok(0);
}
''')
        self.refusal('S_SCOPE')

    def test_root_markers_with_imports_and_prospective_override(self):
        self.entry.write_text(fixtures.worker().replace('module worker;', 'module entry; import leaf;'))
        (self.root/'leaf.vive').write_text('module leaf; pub identity()->Bool { return true; }')
        original=self.entry.read_text(); replacement=original.replace('using replace', 'using keep')
        checked=self.load(source=replacement)
        self.assertTrue(checked.failure_scope_report['module_scope'])
        self.assertEqual(checked.source,replacement); self.assertEqual(self.entry.read_text(),original)
        self.assertTrue(load(self.entry,library()).failure_scope_report['public_admission'])

    def test_imported_marked_helper_cannot_hide_acquisition_from_live_caller(self):
        text=self.entry.read_text().replace('close_choice()->Bool { return true; }','''
domain Done=0..0;
resource HeldChoice using close_choice;
make_choice(arm:w.Arm,tag:w.Value,cleanup:w.Code)->Result[HeldChoice,w.Code];
close_choice(take owner:HeldChoice)->Result[Done,w.Code];
''')
        self.entry.write_text(text+'''
pub held(a:w.Arm,b:w.Arm,x:w.Value,y:w.Value,flow:w.Flow)->Result[w.Total,w.Code] {
  match make_choice(a,x,3) {
    Err(e)=>{return Err(e);}
    Ok(owner)=>{result:=w.run(a,b,x,y,flow);done:=close_choice(owner);return result;}
  }
}
''')
        error=self.refusal('S_RESOURCE')
        self.assertIn('acquiring another owner',error.message)

    def test_final_source_check_rejects_drift_and_equal_byte_retarget(self):
        for retarget in (False,True):
            fixtures.write(self.root); leaf=self.root/'worker.vive'
            if retarget:
                for name in ('left.vive','right.vive'): (self.root/name).write_bytes(leaf.read_bytes())
                leaf.unlink(); leaf.symlink_to('left.vive')
            check=failure_scopes.check_parsed
            def changed(*args,**kwargs):
                result=check(*args,**kwargs)
                if retarget: leaf.unlink(); leaf.symlink_to('right.vive')
                else: leaf.write_text(leaf.read_text()+'// changed\n')
                return result
            with patch.object(failure_scopes,'check_parsed',changed): self.refusal('S_STALE')
            if retarget: leaf.unlink()

    def test_oversized_dependency_and_override_preserve_source_budget(self):
        target=self.root/'worker.vive'; original=target.read_text()
        target.write_text(original+' '*(65537-len(original.encode())))
        self.refusal('S_LIMIT'); target.write_text(original)
        self.refusal('S_LIMIT',source=fixtures.ENTRY+' ' * 65537)

    def test_expansion_budget_is_shared_across_loaded_modules(self):
        additions=[]
        for i in range(12):
            name='extra'+str(i); additions.append('import '+name+';')
            text=fixtures.worker(name=name).replace('  using replace first',
                ''.join('  n'+str(j)+':Code := 0;\n' for j in range(350))+'  using replace first',1)
            (self.root/(name+'.vive')).write_text(text)
        self.entry.write_text(fixtures.ENTRY.replace('module entry;', 'module entry;\n'+'\n'.join(additions)))
        error=self.refusal('S_LIMIT')
        self.assertIn('failure-scope expansion exceeds 8192 syntax nodes',error.message)


if __name__ == '__main__': unittest.main()
