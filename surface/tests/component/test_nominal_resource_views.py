"""An opaque queue can lend its deque without giving away the owner."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, request

VIVE = Path(__file__).resolve().parents[3] / 'vive'
QUEUE = '''import std.owned_deque (Deque, deque_capacity_ref, deque_init, deque_len, deque_pop_front, deque_push_back)
pub domain Count = 0..=4
pub domain Item = 0..=63
pub opaque record Queue items:Deque<word>
pub opaque record Twin items:Deque<word>
pub fn open(cap:Count) -> queue:Queue
  items := deque_init<word>(word(cap))?
  pack queue items

pub fn push(edit q:Queue, item:Item)
  deque_push_back(edit q.items, word(item))?

pub fn pop(edit q:Queue):Item => Item(deque_pop_front(edit q.items)?)
pub fn borrow(r:&Queue):&Deque<word> => &r.items
pub fn length(renamed:&Queue):Count => Count(deque_len(borrow(renamed)?)?)
pub fn capacity(renamed:&Queue):Count => Count(deque_capacity_ref(&renamed.items)?)
pub fn length_twin(renamed:&Twin):Count => Count(deque_len(&renamed.items)?)
'''
CLIENT = '''import queue as q
pub fn run(cap:q.Count, value:q.Item) -> n:q.Count room:q.Count got:q.Item
  using queue := q.open(cap)?
  q.push(edit queue, value)?
  count := q.length(&queue)?
  capacity := q.capacity(&queue)?
  popped := q.pop(edit queue)?
  return count, capacity, popped
'''


def selected(path, name):
    return json.loads(subprocess.check_output([VIVE, 'core-api', path, '--select', name]))


class NominalResourceViews(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.queue = Path(scratch.name) / 'queue.vive'
        self.queue.write_text(QUEUE)
        self.client = self.queue.with_name('client.vive')
        self.client.write_text(CLIENT)

    def rejects(self, path, source, reason):
        with self.assertRaises(Diagnostic) as caught:
            request('check', path=path, source=source)
        self.assertIn(reason, caught.exception.message)

    def test_deque_and_queue_readers_return_the_input_on_both_exits(self):
        for path, reader, ty in (('std.owned_deque', 'deque_len', 'Deque'),
                                 (self.queue, 'length', 'Queue'),
                                 (self.queue, 'capacity', 'Queue')):
            with self.subTest(reader=reader):
                interface = selected(path, reader)
                owner, = interface['nominals']
                self.assertFalse(owner['hostOwned'])
                self.assertFalse(owner['constructible'])
                self.assertIsNone(owner['anchor'])
                self.assertIsNone(owner.get('pairedRoots'))
                procedure, = interface['procedures']
                view, output = procedure['formals']
                self.assertEqual(view['ty']['kind'], 'ref')
                self.assertEqual(view['ty']['element']['name'], ty)
                self.assertTrue(view['entry'] and view['ok'] and view['err'])
                self.assertTrue(output['ok'])
                self.assertFalse(output['entry'] or output['err'])
                self.assertIsNone(output['loanFrom'])

    def test_pop_after_two_reads_in_source_and_exported_program(self):
        output = self.client.parent / 'out' / 'export.vive'
        output.parent.mkdir()
        emitted = request('emit-core-export', path=self.client, entry='run', outputDir=output.parent)
        output.write_text(emitted['core'])
        for path, name in ((self.client, 'run'), (output, emitted['core_entry'])):
            with self.subTest(path=path):
                run = request('run', path=path, entry=name, inputs=[4, 42])
                self.assertEqual(run['observation']['result'], [1, 4, 42])

    def test_equal_carriers_keep_distinct_identities_and_private_fields(self):
        self.rejects(self.client, CLIENT.replace('q.length(', 'q.length_twin('), 'q.Twin')
        self.rejects(self.client, CLIENT + 'pub fn expose(r:&q.Queue):word => r.items.head\n',
                     "record 'q.Queue' is private")
        self.rejects(self.queue, QUEUE + 'pub fn expose(r:&Queue):word => r.items.head\n',
                     "record 'Deque' is private")

    def test_borrowed_fields_cannot_change_origins_or_transfer_the_owner(self):
        view, result = selected(self.queue, 'borrow')['procedures'][0]['formals']
        self.assertEqual(result['loanFrom'], view['name'])
        self.rejects(self.queue, QUEUE + 'pub fn leak(a b:&Queue) -> out:&Deque<word>@a => &b.items\n',
                     "must derive from 'a'")
        self.rejects(self.queue, QUEUE + '''pub fn leak(cap:Count, r:&Queue) -> out:&Deque<word>@r
  using local := open(cap)?
  return &local.items
''', "must derive from 'r'")
        for operation in ('push(edit r, Item(1))?', 'release(move r)?'):
            with self.subTest(operation=operation):
                source = QUEUE + f'''fn release(take q:Queue)
  drop(q)
pub fn reader(r:&Queue)
  {operation}
'''
                self.rejects(self.queue, source, 'expected Queue, found ref<Queue>')
