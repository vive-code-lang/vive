"""Sequential counted workers with equal layouts and independent nominal owners."""
import json
import unittest

from surface.tests.fixtures.counted_collection import BAG, HERE, POLICY, READER, loop_form
from surface.tests.fixtures.packages import workspace
from surface.tests.fixtures.word_resources import word_rows
from surface.tools.native_frontend import Diagnostic, request

SOURCE = """import alpha as a
import beta as b
import std.result (Result)
pub domain Total = 0..=2142
pub domain Failure = 0..=5
pub type Reply = Result<Total, Failure>

pub fn run(first:a.Count, second:b.Count, seed:a.Item, capacity:a.Count, check:bool):Reply
  total:Total := 0
  left := a.run(first,seed,capacity,false)?
  match left
    Complete(amount,_,_) => total = Total(amount)
    OpenRefused => return Reply.Err(0)
    PushRefused(_,_,_) => return Reply.Err(1)
    ReleaseRefused(_,_,_) => return Reply.Err(2)
  right := b.run(second,b.Item(seed),b.Count(capacity),check)?
  match right
    Complete(amount,_,_) => return Reply.Ok(total + Total(amount))
    OpenRefused => return Reply.Err(3)
    PushRefused(_,_,_) => return Reply.Err(4)
    ReleaseRefused(_,_,_) => return Reply.Err(5)

pub fn observe(first second seed capacity check:word) -> tag value:word
  guard check <= 1
  reply := run(a.Count(first),b.Count(second),a.Item(seed),a.Count(capacity),check != 0)?
  match reply
    Ok(amount) => return 0,word(amount)
    Err(code) => return 1,word(code)
"""


def family(work, name, form):
    policy = loop_form(POLICY, form).split('\n', 1)[1]
    reader = READER.split('\n', 2)[2].split('pub fn observe')[0]
    body = (policy + reader).replace('b.', '').replace('p.fill', 'fill')
    (work / (name + '.vive')).write_text(BAG.replace('module bag', 'module ' + name) + '\n' + body)


class CountSequentialFamilies(unittest.TestCase):
    def test_two_nominal_families_keep_their_own_allocation_histories(self):
        packet = HERE / 'sequential'
        rows = json.loads((packet / 'CASES.json').read_text())['histories']
        with workspace() as work:
            path = work / 'entry.vive'
            path.write_text(SOURCE)
            for form in ('count', 'while'):
                for name in ('alpha', 'beta'):
                    family(work, name, form)
                for row, ref, native in word_rows(path, rows, 'observe', packet / 'observer.c', 'vive_sequential'):
                    with self.subTest(form=form, case=row['id']):
                        expected = row['expected']
                        result = expected['result']
                        words = [int(result[0] == 'Err'), result[1]] if result else []
                        common = {'status': expected['status'], 'words': words,
                                  'allocation_attempts': len(expected['requests'])}
                        self.assertEqual(ref, dict(common, elements_held=0, fault=None))
                        self.assertEqual(native, dict(common, requested_bytes=expected['requests'],
                                                      successful_allocations=expected['successful_allocations'],
                                                      released_blocks=expected['released_blocks'],
                                                      live_blocks=expected['live_blocks'],
                                                      physical_outputs=words or [987654321,987654322]))

    def test_three_simultaneous_owners_remain_distinct(self):
        with workspace() as work:
            for name in ('alpha', 'beta', 'gamma'):
                family(work, name, 'count')
            path = work / 'entry.vive'
            source = 'import gamma as c\n' + SOURCE + """
pub fn together():word
  using x := a.acquire(a.Count(0))?
  using y := b.acquire(b.Count(0))?
  using z := c.acquire(c.Count(0))?
  guard a.fill(edit x,a.Count(1),a.Item(2),false)?
  guard b.fill(edit y,b.Count(1),b.Item(3),false)?
  guard c.fill(edit z,c.Count(1),c.Item(4),false)?
  first := a.pop(edit x)?
  second := b.pop(edit y)?
  third := c.pop(edit z)?
  return word(first)*100 + word(second)*10 + word(third)
"""
            path.write_text(source)
            observed = request('run', path=path, entry='together', inputs=[])['observation']
            self.assertEqual(observed, dict(status='ok', result=234))
            path.write_text(source.replace('c.fill(edit z', 'c.fill(edit y'))
            with self.assertRaisesRegex(Diagnostic, 'Numbers'):
                request('api', path=path)
