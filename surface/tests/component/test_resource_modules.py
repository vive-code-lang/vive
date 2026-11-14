"""Frozen module privacy and provider identity; native execution is separate."""
import copy
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared
from surface.tools import context, edit
from surface.tests.component.test_nested_owners import interface

HERE = Path(__file__).resolve().parents[1] / 'modules/resources'
PROVIDER = HERE.parents[1] / 'resources/nested/library.vive'


def library(data=None):
    return CoreLibrary(PROVIDER, interface() if data is None else data)


def fixture(root):
    for path in HERE.glob('*.vive'):
        shutil.copy(path, root/path.name)
    return root/'entry.vive'


class ResourceModules(unittest.TestCase):
    def test_lexical_finalizers_and_nominals_survive_both_emitters(self):
        for root in ('entry.vive', 'clean.vive'):
            checked = load(HERE/root, library())
            self.assertEqual(set(checked.resources), {'worker.Lease', 'mirror.Lease'})
            for name in ('worker', 'mirror'):
                self.assertEqual(checked.resources[name+'.Lease'].text, name+'.finish')
                self.assertEqual(checked.externals[name+'.finish'].nominal, name+'.Lease')
                self.assertEqual(checked.externals[name+'.finish'].procedure, 'finish')
            for entry in ('run', 'mirrored'):
                for strategy in ('inline', 'shared'):
                    with self.subTest(root=root, entry=entry, strategy=strategy):
                        text, _ = (Emitter(checked).program_export(entry) if strategy=='inline'
                                   else emit_shared(checked, entry))
                        self.assertIn('call finish ', text)
                        self.assertNotIn('call worker.finish ', text)
                        self.assertNotIn('call mirror.finish ', text)
                        self.assertNotIn(':worker.Lease', text)
                        self.assertNotIn(':mirror.Lease', text)

    def test_frozen_privacy_and_custody_refusals(self):
        for case in json.loads((HERE/'rejections.json').read_text())['cases']:
            with self.subTest(case=case['id']), tempfile.TemporaryDirectory() as directory:
                root = Path(directory); entry = fixture(root)
                target = root/case['target']; source = target.read_text()
                source = (source+'\n'+case['append'] if 'append' in case
                          else source.replace(*case['replace']))
                target.write_text(source)
                with self.assertRaises(Diagnostic) as caught: load(entry, library())
                self.assertEqual(caught.exception.code, case['diagnostic'])
                self.assertEqual(caught.exception.token.source, case['target'])

    def test_library_is_required_and_refusing_finalizer_is_not_consumption(self):
        with self.assertRaises(Diagnostic) as caught: load(HERE/'entry.vive')
        self.assertEqual(caught.exception.code, 'S_LIBRARY')
        data = copy.deepcopy(interface())
        data['procedures'][-1]['formals'][0]['err'] = True
        with self.assertRaises(Diagnostic) as caught: load(HERE/'entry.vive', library(data))
        self.assertEqual(caught.exception.code, 'S_LIBRARY')

    def test_importing_preserves_refusals_and_explicit_stack_adoption(self):
        cases=json.loads((PROVIDER.parent/'rejections.json').read_text())['cases']
        adoption=json.loads((PROVIDER.parent.parent/'stack-four/ADOPTION.json').read_text())['adoptions'][0]
        for case in cases:
            with self.subTest(case=case['id']), tempfile.TemporaryDirectory() as directory:
                root=Path(directory)
                source='module worker;'+case['source'].split(';',1)[1]
                source=source.replace('domain ', 'pub domain ').replace('sum Report', 'pub sum Report')
                (root/'worker.vive').write_text(source)
                entry=root/'entry.vive'
                entry.write_text('module entry; import worker; pub domain N=0..1; pub run(n:N)->N{return n;}')
                if case['id']==adoption['original_case']['id']:
                    self.assertEqual(case,adoption['original_case'])
                    load(entry,library())  # Same declared Source-only adoption through an import.
                    continue
                with self.assertRaises(Diagnostic) as caught:load(entry,library())
                self.assertEqual(caught.exception.code,case['diagnostic'])

    def test_imported_acquiring_wrapper_cannot_hide_a_live_callers_owner(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);fixture(root);entry=root/'clean.vive'
            entry.write_text(entry.read_text()+'''
resource Lease using finish;
open_inner()->Result[Lease,w.Open];
finish(take owner:Lease)->Result[w.Done,w.Close];
pub held(flow:w.Flow,value:w.Value)->w.Report {
  match open_inner() {
    Err(e)=>{return OpenInner(e);}
    Ok(h)=>{result:=w.run(flow,value);done:=finish(h);return result;}
  }
}
''')
            with self.assertRaises(Diagnostic) as caught:load(entry,library())
            self.assertEqual(caught.exception.code,'S_RESOURCE')
            self.assertIn('acquiring',caught.exception.message)

    def test_public_api_closes_only_values_and_aliases_keep_identity(self):
        checked = load(HERE/'entry.vive', library()); api = checked.api('run')
        self.assertEqual(set(api['sums']), {'worker.Report'})
        self.assertNotIn('Lease', json.dumps(api))
        self.assertNotIn('finish', json.dumps(api))
        with tempfile.TemporaryDirectory() as directory:
            entry = fixture(Path(directory))
            entry.write_text(entry.read_text().replace('as w;', 'as q;').replace('w.', 'q.'))
            self.assertEqual(load(entry, library()).api(), checked.api())

    def test_context_tracks_private_dependency_without_granting_call_access(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory); entry = fixture(root)
            before = context.inspect(entry, 'run', library=library(), dependencies=True)
            self.assertEqual(before['resources']['worker.Lease']['trap_finalizer'], 'worker.finish')
            self.assertEqual(before['functions']['worker.finish']['body'], 'Core binding')
            worker = root/'worker.vive'
            worker.write_text(worker.read_text()+'\n// private source edit\n')
            after = context.inspect(entry, 'run', library=library(), dependencies=True)
            self.assertNotEqual(before['revision'], after['revision'])
            # The edit tool has no provider argument; it must not falsely certify
            # this graph using only the dependency source revision.
            self.assertEqual(edit.inspect(entry, 'run')['validation'], 'surface-check-failed')


if __name__ == '__main__': unittest.main()
