"""Nested settlement keeps the exact permit across both observer and terminal exits."""
from pathlib import Path
import tempfile
import unittest

from surface.tests.operations.read_receiver import PROTOCOL, edit_procedure, replace_once, write_pair
from surface.tests.operations.settlement.control import AMBIENT, GENERATION, refuse, sources
from surface.tools.context import inspect
from surface.tools.native_frontend import Diagnostic, request


class Settlement(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.directory = Path(temp.name)
        self.path = self.directory / 'protocol.vive'
        self.client = self.path.with_name('client.vive')

    def observe(self, provider, client):
        write_pair(self.directory, provider, client)
        return request('run', path=self.path, entry='fixture_observe', inputs=[7, 1])['observation']

    def test_refused_observer_returns_generation_and_refused_close_consumes_permit(self):
        provider, client = sources(GENERATION)
        changed = refuse(provider, ['close_ready', 'fixture_read_generation'])
        self.assertEqual(self.observe(changed, client), dict(status='ok', result=[1, 1, 8]))
        selected = inspect(self.client, 'finish')['functions']
        self.assertEqual(selected['finish']['failure'], [['late', 'LateAck@slot']])
        self.assertEqual(selected['protocol.vive::close_ready']['frame']['err'], ['slot:slice<word>'])
        self.assertIn('value:word', selected['protocol.vive::fixture_read_generation']['frame']['err'])

    def test_error_locates_spent_receipt_wrong_phase_or_lost_duty(self):
        provider, client = sources(GENERATION)
        write_pair(self.directory, refuse(provider, ['close_ready']), client)
        for old, new, reason in [
            (' ! late', '', "'late' must be vacant"),
            ('invoke late_ack(..)?', 'invoke late_ack(..)?\n  drop(notice)', "'notice' is not definitely live"),
            ('slot, next, following', 'slot, done, following', 'expected .*Ready, found .*Settled'),
            ('invoke close_ready(slot, next) else closed', 'drop(next)', 'Ready.*no implicit disposer'),
            ('invoke close_ready(slot, next) else closed', 'invoke close_ready(slot, next)?', "'late' is not definitely live"),
            ('return 1, following', 'return 1', 'expected 2 return values'),
        ]:
            with self.subTest(change=new):
                text = replace_once(client, old, new)
                with self.assertRaisesRegex(Diagnostic, reason) as caught:
                    request('check', path=self.client, source=text)
                diag = caught.exception.record()
                self.assertTrue(diag['source'].endswith('client.vive'))
                line = text.splitlines()[diag['line'] - 1]
                self.assertIn(new.splitlines()[-1].strip() if new else 'invoke late_ack', line)

    def test_added_ambient_result_requires_a_destination(self):
        provider, client = sources(AMBIENT)
        provider = refuse(provider, ['fixture_measure_root'])
        self.assertEqual(self.observe(provider, client)['result'], [1, 1])
        provider = replace_once(provider, 'size?:word) ok slot size err slot size',
                                'size?:word, stamp?:word) ok slot size stamp err slot size stamp')
        provider = replace_once(provider, 'slice.len size slot', 'set stamp 37\n  slice.len size slot')
        with self.assertRaisesRegex(Diagnostic, 'expects 3 arguments'):
            self.observe(provider, client)
        repaired = replace_once(client, 'slot, size)', 'slot, size, stamp)')
        self.assertEqual(self.observe(provider, repaired)['result'], [1, 1])
        frame = inspect(self.client, 'finish')['functions']['protocol.vive::fixture_measure_root']['frame']
        self.assertIn('stamp:word', frame['err'])

    def test_renamed_output_and_changed_refusal_are_rechecked(self):
        provider, client = sources(GENERATION)
        named = replace_once(client, 'fixture_read_generation(slot, next, following)',
                             'fixture_read_generation(.., ready: next, value: following)')
        renamed = edit_procedure(provider, 'fixture_read_generation', lambda body: body.replace('value', 'revision'))
        with self.assertRaisesRegex(Diagnostic, 'value'):
            self.observe(renamed, named)
        repaired = replace_once(named, 'value: following', 'revision: following')
        self.assertEqual(self.observe(renamed, repaired)['result'], [1, 1, 8])
        changed = edit_procedure(provider, 'fixture_read_generation', lambda body:
            body.replace('err slot ready value', 'err slot ready').replace('return ok', 'drop value\n  return err'))
        with self.assertRaisesRegex(Diagnostic, "'following' is not definitely live"):
            self.observe(changed, client)

    def test_forwarding_cannot_guess_between_two_equal_type_permits(self):
        client = '''import "protocol.vive" (Settled, close_ready, recycle)
fn choose(slot:word[], take first:Settled@slot, second:Settled@slot) -> reused:word ! first
  if try invoke recycle(.., done: first)
    invoke close_ready(slot, next) else closed
    closed:
    return 1
  return 0
'''
        write_pair(self.directory, PROTOCOL.read_text(), client)
        frame = inspect(self.client, 'choose')['functions']['choose']
        self.assertEqual(frame['parameters'][-1], ['second', 'Settled@slot', 'read'])
        with self.assertRaisesRegex(Diagnostic, "no visible place 'done'"):
            request('check', path=self.client, source=replace_once(client, ', done: first', ''))
