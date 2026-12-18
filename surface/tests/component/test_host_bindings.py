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
    def test_static_names_bind_host_operands_and_leave_commands_fixed(self):
        for read in ('get row rows get', 'get(row, rows, get)', 'get(\n      row, rows, get)'):
            source = f"""pub host Row value:word
pub host Store items:Row[]
family Read(`field`)
  pub fn probe(store:Store):word
    static len := 3
    static get := 1
    rows := store.items
    let row:Row
    let n count:word
    if try {read} then field n row Row.value
    else return len
    len count rows
    return n + field + count
instantiate Read(5)
"""
            for items, expected in (([], 3), ([{'value': 7}, {'value': 9}], 16)):
                result = request('run', path='<source>', source=source, entry='probe',
                                 inputs=[{'items': items}])
                self.assertEqual(result['observation'], {'status': 'ok', 'result': expected})

    def test_static_columns_distinguish_host_statements_from_value_arms(self):
        source = """pub host Row value:word
fn plus(x y:word):word => x +% y
pub fn probe(row:Row) -> n:word
  match 0
    static for field in [0]
      field => field n row Row.value
    _ => return 0
  let other:word
  static field := 1
  for i in 0..1 where try field other row Row.value
    n = n +% other +% field
  static for len in [plus]
    n = match 0
      0 => len(n, n)
      _ => 0
"""
        result = request('run', path='<source>', source=source, entry='probe',
                         inputs=[{'value': 3}])
        self.assertEqual(result['observation'], {'status': 'ok', 'result': 14})

    def test_host_verb_can_supply_a_variant_arm_name(self):
        source = """family Emit(field)
  pub variant Choice
    Default
    field left:word
    derive copy forget
instantiate Emit(Sample)
pub fn probe():word => Choice::Sample
"""
        result = request('run', path='<source>', source=source, entry='probe', inputs=[])
        self.assertEqual(result['observation'], {'status': 'ok', 'result': 1})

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
