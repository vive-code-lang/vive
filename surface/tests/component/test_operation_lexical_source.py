"""An ordinary typed read client must settle every receipt on its own edge."""
from pathlib import Path
import tempfile
import unittest

from surface.tests.operations.whole_read.lexical.check import prepare, replace_once
from surface.tools.authored_source import Graph
from surface.tools.context import inspect
from surface.tools.native_frontend import Diagnostic, request


class ReadContinuations(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.entry = prepare(self.root)

    def test_private_frame_and_source_positions(self):
        source = ('# λ\n' + self.entry.read_text()).replace('\n', '\r\n')
        self.entry.write_bytes(source.encode())
        selected = inspect(self.entry, 'finish_read')
        frame = selected['functions']['finish_read']
        self.assertFalse(frame['public'])
        self.assertEqual(frame['line'], 4)
        self.assertIn(frame['header'] + frame['body'], source)
        self.assertEqual(frame['parameters'], [
            ['slot', 'word[]', 'read'], ['both', 'Read<Both>@slot', 'take'],
            ['target', 'Receipt<Target>@slot', 'take'], ['ack', 'Receipt<Ack>@slot', 'take']])
        self.assertEqual(frame['success'], [[name, 'word'] for name in ('kind', 'payload', 'identity', 'receipt')])
        self.assertEqual(frame['failure'], [])
        self.assertEqual(selected['callers'], ['probe'])
        self.assertEqual(set(frame['calls']), {'provider.vive::' + name for name in
            ('target_first', 'late_ack', 'recycle', 'on_pending', 'on_late', 'on_ready', 'on_retired')})
        other = self.root / 'caller.vive'
        other.write_text('import "entry.vive" (finish_read)\n')
        with self.assertRaisesRegex(Diagnostic, 'finish_read'):
            request('check', path=other)

    def test_invalid_receipt_anchor_and_lost_duties(self):
        source = self.entry.read_text()
        for old, new, reason in [
            (', take ack:Receipt<Ack>@slot', '', "'ack'"),
            ('notice: target', 'notice: ack', 'Receipt<Target>'),
            ('Receipt<Ack>@slot)', 'Receipt<Ack>@target)', "'ack'"),
            ('invoke on_late(..)?', 'invoke recycle(.., done: late)?', 'Settled'),
            ('invoke on_pending(..)?', 'fail', "'both'"),
            ('on_ready(..)', 'on_ready(.., payload: identity)', "'payload'"),
            ('(setup_read,', '(decode_target, setup_read,', 'does not export'),
            ('value: 0', 'value: 18446744073709551616', 'out of range'),
        ]:
            with self.subTest(change=new):
                self.entry.write_text(replace_once(source, old, new))
                with self.assertRaisesRegex(Diagnostic, reason):
                    inspect(self.entry, 'finish_read')

    def test_provider_edit_invalidates_snapshot_and_changes_binding(self):
        snapshot = Graph(self.entry, self.entry.read_bytes())
        for key, result in [
            ('reorder-fresh', [2, 0, 10, 0]), ('reorder-stale', [0, 10, 0, 2]),
            ('rename-repaired', [2, 0, 10, 0]), ('swap-source-outputs', [2, 10, 0, 0]),
        ]:
            with self.subTest(change=key):
                prepare(self.root, key)
                observed = request('run', path=self.entry, entry='probe', inputs=[9, 9, 9])
                self.assertEqual(observed['observation'], dict(status='ok', result=result))
        prepare(self.root, 'rename-unrepaired')
        with self.assertRaisesRegex(Diagnostic, 'S_STALE'):
            snapshot.selection('finish_read')
        with self.assertRaisesRegex(Diagnostic, 'identity'):
            inspect(self.entry, 'finish_read')

    def test_new_borrow_and_retained_failure_require_visible_places(self):
        prepare(self.root, 'ambient-input')
        selected = inspect(self.entry, 'finish_read')['functions']
        frame = selected['provider.vive::late_ack']['frame']
        for edge in ('entry', 'ok', 'err'):
            self.assertIn('context:buffer<word>', frame[edge])
        self.entry.write_text(replace_once(self.entry.read_text(), ', context: data', ''))
        with self.assertRaisesRegex(Diagnostic, 'context'):
            inspect(self.entry, 'finish_read')
        prepare(self.root, 'retained-unhandled')
        with self.assertRaisesRegex(Diagnostic, "'data' must be vacant"):
            inspect(self.entry, 'finish_read')
        prepare(self.root, 'retained-handled')
        observed = request('run', path=self.entry, entry='probe', inputs=[9, 9, 8])
        self.assertEqual(observed['observation'], dict(status='ok', result=[3, 0, 0, 0]))
