"""Imported mutable workers retain Source authority and release the parent at join."""
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous
from surface.tools import edit

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT/'surface/tests/concurrency/disjoint-byte-modules'


class DisjointByteModules(unittest.TestCase):
    core_admits = previous.UnchangedScalarMatch.core_admits

    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix='vive-disjoint-byte-modules-')
        self.addCleanup(temporary.cleanup)
        self.directory = Path(temporary.name)
        for name in ('source.vive', 'worker.vive'):
            shutil.copy2(PACKET/name, self.directory/name)
        self.entry = self.directory/'source.vive'
        self.worker = self.directory/'worker.vive'

    def test_imported_numeric_contracts_and_explicit_public_worker(self):
        checked = load(self.entry)
        fn = checked.api('run')['functions']['run']
        self.assertEqual(fn['parameters'], [
            ['input', 'Bytes'], ['split', 'disjoint_byte_modules.Index'], ['a', 'worker.Value'],
            ['b', 'worker.Value'], ['front', 'worker.Mode'], ['back', 'worker.Mode']])
        self.assertEqual(fn['access'], {'input': 'edit'})
        self.assertEqual(fn['result'], {'Result': ['disjoint_byte_modules.Total', 'disjoint_byte_modules.Launch']})
        self.assertEqual(fn['effects'], ['spawn'])
        worker = load(self.worker)
        api = worker.api('paint')
        paint = api['functions']['paint']
        self.assertEqual(paint['parameters'], [['lane', 'Bytes'], ['value', 'Value'], ['mode', 'Mode']])
        self.assertEqual(paint['access'], {'lane': 'edit'})
        self.assertEqual(paint['result'], {'Result': ['Count', 'Code']})
        self.assertNotIn('effects', paint)
        self.assertTrue(worker.functions['paint']['public'])
        self.assertNotIn('Small', api['domains'])

    def test_parent_read_and_store_after_join_emit_and_Core_admits_both_modes(self):
        checked = load(self.entry)
        postjoin = 'if split<extent { input[0]=w.Value(input[split]); }'
        source = self.entry.read_text()
        self.assertEqual(source.count(postjoin), 1)
        self.assertLess(source.index('background := await child;'), source.index(postjoin))
        parent_line = source[:source.index(postjoin)].count('\n')+1
        for mode in ('inline', 'shared'):
            with self.subTest(mode=mode):
                core, mapping = export(checked, 'run', calls=mode)
                self.assertEqual(sum(line.strip().startswith('parallel ') for line in core.splitlines()), 1)
                self.assertIn('root[0,pivot]', core)
                self.assertIn('root[pivot,tail]', core)
                self.assertEqual({Path(row['source']).name for row in mapping}, {'source.vive', 'worker.vive'})
                mapped = [core.splitlines()[row['core_line']-1] for row in mapping
                          if Path(row['source']).name == 'source.vive' and row['line'] == parent_line]
                self.assertTrue(any(line.strip().startswith('bytes.load ') for line in mapped))
                self.assertTrue(any(line.strip().startswith('bytes.store ') for line in mapped))
                target = self.directory/(mode+'-core.vive')
                target.write_text(core)
                self.core_admits(target)

    def test_dependency_body_edit_keeps_API_but_invalidates_editor_revision(self):
        checked = load(self.entry)
        api = checked.api('run')
        before = edit.inspect(self.entry, 'run')
        original = self.entry.read_bytes()
        text = self.worker.read_text()
        self.assertEqual(text.count('return Err(19);'), 1)
        self.worker.write_text(text.replace('return Err(19);', 'return Err(18);', 1))
        self.assertEqual(load(self.entry).api('run'), api)
        after = edit.inspect(self.entry, 'run')
        self.assertEqual(after['validation'], 'surface-check-passed')
        self.assertEqual(after['revision_scope'], 'complete-module-source-graph')
        self.assertNotEqual(after['revision'], before['revision'])
        with self.assertRaises(edit.EditError) as caught:
            edit.apply(self.entry, 'run', before['revision'], before['body'])
        self.assertEqual(caught.exception.code, 'E_STALE')
        self.assertEqual(self.entry.read_bytes(), original)

    def test_worker_effect_header_is_rechecked_and_invalidates_editor_revision(self):
        load(self.entry)
        before = edit.inspect(self.entry, 'run')
        original = self.entry.read_bytes()
        header = 'pub paint(edit lane:Bytes,value:Value,mode:Mode)->Result[Count,Code]'
        text = self.worker.read_text()
        self.assertEqual(text.count(header+' {'), 1)
        self.worker.write_text(text.replace(header+' {', header+' !{spawn} {', 1))
        with self.assertRaises(Diagnostic) as caught:
            load(self.entry)
        self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')
        self.assertNotEqual(edit.inspect(self.entry, 'run')['revision'], before['revision'])
        with self.assertRaises(edit.EditError) as stale:
            edit.apply(self.entry, 'run', before['revision'], before['body'])
        self.assertEqual(stale.exception.code, 'E_STALE')
        self.assertEqual(self.entry.read_bytes(), original)
