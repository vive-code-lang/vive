"""A completion may release its backing while still returning the late duty."""
from pathlib import Path
import tempfile
import unittest

from surface.tests.operations.read_receiver import edit_procedure, replace_once, write_pair
from surface.tests.operations.split.control import CLIENT, PROVIDER, ordered
from surface.tools.context import inspect
from surface.tools.native_frontend import Diagnostic, request


class CompletionBodies(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.path = write_pair(Path(temp.name), PROVIDER, CLIENT)
        self.client = self.path.with_name('client.vive')

    def test_sample_does_not_change_the_identity_duty(self):
        selected = inspect(self.client, 'fixture_finish', expand=['split'])['functions']
        before = selected['split']
        after = selected['fixture_finish']
        self.assertFalse(before['public'])
        self.assertEqual(before['success'], [['data', 'buffer<word>'], ['late', 'LateAck@slot']])
        self.assertEqual(after['success'], [['observed', 'word'], ['late', 'LateAck@slot']])
        self.assertEqual(before['failure'], [['both', 'Read<Both>@slot']])
        self.assertEqual(before['failure'], after['failure'])
        reply = request('run', path=self.path, entry='fixture_observe', inputs=[7, 1])
        self.assertEqual(reply['observation'], dict(status='ok', result=[1, 0, 1, 1, 8]))

    def test_spent_receipt_live_backing_and_illegal_propagation(self):
        for old, new, reason in [
            ('drop(data)', 'return', "'data' must be vacant"),
            ('drop(data)', 'drop(data)\n  observed = data.len', "'data' is not definitely live"),
            ('invoke split(..)?', 'invoke split(..)?\n  drop(notice)', "'notice' is not definitely live"),
            ('invoke split(..)?', 'invoke split(.., late: data)?', 'duplicate slot'),
            ('invoke sample(..) else release', 'invoke sample(..)?', "'both' is not definitely live"),
            ('observed = 777', 'observed = 18446744073709551616', 'word'),
        ]:
            with self.subTest(change=new):
                with self.assertRaisesRegex(Diagnostic, reason) as caught:
                    request('check', path=self.client, source=replace_once(CLIENT, old, new))
                self.assertTrue(caught.exception.record()['source'].endswith('client.vive'))

    def test_changed_refusal_invalidates_literal_binding(self):
        before = inspect(self.client, 'split')
        def consume_value(body):
            body = replace_once(body, 'err slot both value', 'err slot both')
            return replace_once(body, 'wrong:\n  return err', 'wrong:\n  drop value\n  return err')
        self.path.write_text(edit_procedure(PROVIDER, 'target_first', consume_value))
        with self.assertRaisesRegex(Diagnostic, 'read-only scalar parameter'):
            inspect(self.client, 'split')
        self.path.write_text(PROVIDER)
        self.assertEqual(inspect(self.client, 'split'), before)

    def test_interleaved_duty_preserves_named_destinations(self):
        self.client.write_text(ordered(['late', 'second', 'first']))
        reply = request('run', path=self.path, entry='fixture_observe', inputs=[7, 1])
        self.assertEqual(reply['observation'], dict(status='ok', result=[1, 1020, 1, 1, 8]))
