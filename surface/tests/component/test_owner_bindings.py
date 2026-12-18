"""An imported worker can return a taken resource in its original slot."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, request

ROOT = Path(__file__).resolve().parents[3]
PROVIDER = ROOT / 'surface/tests/interfaces/provider.vive'
WRAPPERS = '''import provider (Ticket, issue, consume, try_consume)
pub fn retain_ok(take h:Ticket, mode:word) -> h ! error:word
  if mode == 0 then return
  if try invoke consume(h, mode, error)
    fail 9
  fail

pub fn retain_err(take h:Ticket, mode:word) ! h
  if try invoke try_consume(h, mode)
    return
  fail
'''
ENTRY = '''pub fn run(left right:word):word
  h := issue(left)
  if try invoke retain_ok(move h, right, code)
    if try invoke retain_err(move h, left)
      return 1
    if try invoke consume(h, 0, error)
      return 2
    return error
  return code
'''


class OwnerBindings(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        shutil.copy(PROVIDER, scratch.name)
        self.path = Path(scratch.name) / 'client.vive'
        self.path.write_text(WRAPPERS + ENTRY)

    def test_each_exit_controls_custody_of_the_same_slot(self):
        api = json.loads(subprocess.check_output([ROOT/'vive', 'core-api', self.path]))
        frames = {p['name']: [(f['name'], f['entry'], f['ok'], f['err']) for f in p['formals']]
                  for p in api['procedures']}
        mode = ('mode', True, True, True)
        self.assertEqual(frames['retain_ok'], [('h', True, True, False), mode,
                                               ('error', False, False, True)])
        self.assertEqual(frames['retain_err'], [('h', True, False, True), mode])
        for inputs, expected in [([0, 0], 1), ([4, 0], 2), ([4, 1], 4)]:
            run = request('run', path=self.path, entry='run', inputs=inputs)
            self.assertEqual(run['observation']['result'], expected)

    def test_unreported_or_unsettled_taken_owner_is_rejected(self):
        for before, after, slot in [(' -> h ! error:', ' ! error:', 'h'),
                                    (' ! h\n', '\n', 'h'),
                                    ('take h:Ticket', 'take h second:Ticket', 'second')]:
            with self.subTest(before=before), self.assertRaises(Diagnostic) as caught:
                request('check', path=self.path, source=WRAPPERS.replace(before, after))
            self.assertIn(f"'{slot}' must be vacant", caught.exception.message)

    def test_edit_cannot_supply_a_fresh_ticket_and_scalar_cannot_claim_a_loan(self):
        for source, reason in [
                ('pub fn take_one(edit h:Ticket) -> x:Ticket => move h', 'not definitely live'),
                ('pub fn duplicate(edit h:Ticket) -> x:Ticket => h', 'does not permit copying'),
                ('pub fn bad(a:word) -> x:word@a => a', 'borrowed result')]:
            with self.subTest(source=source), self.assertRaises(Diagnostic) as caught:
                request('check', path=self.path, source=WRAPPERS + source + '\n')
            self.assertIn(reason, caught.exception.message)

    def test_physical_calls_require_the_original_nominal_and_every_slot(self):
        wrong = WRAPPERS.replace('pub fn retain_ok(take h:Ticket',
                                 'resource Other value:word\npub fn retain_ok(take h:Other')
        missing = WRAPPERS.replace('consume(h, mode, error)', 'consume(h, mode)')
        for source, reason in [(wrong, 'expected Ticket, found Other'), (missing, 'expects 3')]:
            with self.subTest(reason=reason), self.assertRaises(Diagnostic) as caught:
                request('check', path=self.path, source=source)
            self.assertIn(reason, caught.exception.message)

    def test_consuming_physical_input_needs_transfer_even_if_refusal_returns_it(self):
        source = '''proc release<T> in held:T stage:word tag?:word ok stage tag err held stage
  eq stage 1 -> decline done
done:
  drop held
  set tag 17
  return ok
decline:
  return err
end
pub fn run(stage:word):word
  using on fail held := owner.new(1)
  '''
        for call in ('return release(move held, stage)',
                     'let tag:word\n  invoke release(held, stage, tag)?\n  return tag'):
            for stage, status, value in [(0, 'ok', 17), (1, 'err', None)]:
                with self.subTest(call=call, stage=stage):
                    run = request('run', path=self.path, source=source + call, entry='run', inputs=[stage])
                    self.assertEqual(run['observation'], dict(status=status, result=value))
        for operand, reason in [('held', 'copy'), ('edit held', 'move')]:
            with self.subTest(operand=operand), self.assertRaisesRegex(Diagnostic, reason):
                request('check', path=self.path, source=source + f'return release({operand}, stage)')
