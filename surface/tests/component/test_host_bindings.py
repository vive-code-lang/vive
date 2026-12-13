"""Bind reordered host inputs and a shared output through a physical frame."""
import unittest

from surface.tools.native_frontend import Diagnostic, request

PROVIDER = """pub host Order count:word
pub host Index count:word
pub proc choose in val order:Order val index:Index val key:word out?:word ok = out err = out
  eq key 0 -> from_order from_index
from_order:
  field out order Order.count
  return ok
from_index:
  field out index Index.count
  return err
end
"""
CALLER = """pub fn bind(index:Index, key:word, order:Order) -> n:word ! n
  let answer:word
  if try invoke choose(.., out:answer) return answer
  fail answer
"""


class HostBindings(unittest.TestCase):
    def test_forward_each_root_by_name_on_both_exits(self):
        for key, expected in ((0, {'status': 'ok', 'result': 51}),
                              (1, {'status': 'err', 'result': None, 'error': 31})):
            with self.subTest(key=key):
                result = request('run', path='<source>', source=PROVIDER + CALLER, entry='bind',
                                 inputs=[{'count': 31}, key, {'count': 51}])
                self.assertEqual(result['observation'], expected)

    def test_equal_layout_cannot_replace_nominal_identity(self):
        for actuals, message in (('index, order, key, answer', 'expected Order, found Index'),
                                 ('order, order, key, answer', 'duplicate slot'),
                                 ('order, index, key', 'expects 4 arguments'),
                                 ('.., out:answer, out:answer', 'unique names')):
            with self.subTest(actuals=actuals), self.assertRaisesRegex(Diagnostic, message):
                caller = CALLER.replace('.., out:answer', actuals)
                request('check', path='<source>', source=PROVIDER + caller)

    def test_output_cannot_be_read_on_an_exit_that_does_not_publish_it(self):
        provider = PROVIDER.replace('err = out', 'err =').replace('  field out index Index.count\n', '')
        with self.assertRaisesRegex(Diagnostic, 'answer'):
            request('check', path='<source>', source=provider + CALLER)
