"""Check generic owner settlement through source imports and concrete calls."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, request

VIVE = Path(__file__).resolve().parents[3] / 'vive'
LIBRARY = '''pub resource Ticket<T> value:T
pub fn issue<T>(take value:T) -> ticket:Ticket<T>
  pack ticket value
pub fn finish<T>(take h:Ticket<T>) -> payload:T
  unpack h payload
pub fn release<T>(take h:buffer<T>)
  drop(h)
'''
CLIENT = '''import ticket (Ticket, issue, finish, release)
pub fn id(x:word):word
  copy := x
  t := issue<word>(move copy)?
  return finish<word>(move t)?
'''
BUFFER = '''pub fn hold(take b:buffer<word>)
  t := issue<buffer<word>>(move b)?
  payload := finish<buffer<word>>(move t)?
  release<word>(move payload)?
'''


class CoreInstances(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.library = Path(scratch.name) / 'ticket.vive'
        self.library.write_text(LIBRARY)
        self.client = self.library.with_name('client.vive')

    def selected(self, path, name):
        output = subprocess.check_output([VIVE, 'core-api', path, '--within', '--select', name])
        return json.loads(output)['procedures'][0]

    def test_explicit_and_inferred_calls_preserve_the_generic_owner_frame(self):
        finish = self.selected(self.library, 'finish')
        handle, payload = finish['formals']
        self.assertEqual(handle['ty']['arguments'], [payload['ty']])
        self.assertTrue(handle['entry'])
        self.assertFalse(handle['ok'] or handle['err'])
        self.assertTrue(payload['ok'])
        self.assertFalse(payload['entry'] or payload['err'])
        for callee in ('finish<word>', 'finish'):
            source = CLIENT.replace('finish<word>', callee) + BUFFER
            run = request('run', path=self.client, source=source, entry='id', inputs=[31])
            self.assertEqual(run['observation']['result'], 31)
        self.assertEqual(self.selected(self.library, 'finish'), finish)

    def test_unknown_type_arity_and_wrong_concrete_carriers(self):
        for callee, reason in [('absent<word>', 'absent'), ('finish<word,word>', '1 type argument'),
                               ('finish<Item>', 'Item'), ('finish<i8>', 'i8'),
                               ('finish<buffer<word>>', 'Ticket<word>')]:
            with self.subTest(callee=callee), self.assertRaises(Diagnostic) as caught:
                request('check', path=self.client, source=CLIENT.replace('finish<word>', callee))
            self.assertIn(reason, caught.exception.message)

    def test_order_and_key_bounds_follow_the_imported_instance(self):
        for bound, field in [('key', 'keyParams'), ('ord', 'orderParams')]:
            with self.subTest(bound=bound):
                self.library.write_text(LIBRARY.replace('finish<T>', f'finish<T:{bound}>'))
                self.assertEqual(self.selected(self.library, 'finish')[field], ['T'])
                request('check', path=self.client, source=CLIENT)
                with self.assertRaises(Diagnostic) as caught:
                    request('check', path=self.client, source=CLIENT + BUFFER)
                self.assertIn('buffer<word>', caught.exception.message)

    def test_finite_float_parameter_cannot_be_replaced_by_word(self):
        src = 'fn id<F:float>(x:F):F => x\npub fn use(x:f32):f32 => id<f32>(x)?\n'
        self.client.write_text(src)
        self.assertEqual(self.selected(self.client, 'id')['finiteDomains'], {'F': ['f32', 'f64']})
        with self.assertRaises(Diagnostic):
            request('check', path=self.client, source=src.replace('f32', 'word'))
