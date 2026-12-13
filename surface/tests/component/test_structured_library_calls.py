"""Exercise imported result masks, value snapshots and guarded payloads."""
import json
from pathlib import Path
import unittest

from surface.tools.json_wire import encode
from surface.tools.native_frontend import Diagnostic, request

HERE = Path(__file__).resolve().parents[1] / 'libraries/multi-output'


class StructuredLibraryCalls(unittest.TestCase):
    def test_triple_and_guarded_discards(self):
        rows = json.loads((HERE / 'cases.json').read_text())['cases']
        for row in rows:
            entry, inputs = row['entry'], row['inputs']
            with self.subTest(entry=entry, inputs=inputs):
                args = dict(path=HERE / 'triples.vive', entry=entry, inputs=encode(inputs))
                if inputs[0] > 9 or len(inputs) == 2 and inputs[1] > 1:
                    with self.assertRaises(Diagnostic) as error:
                        request('run', **args)
                    self.assertEqual(error.exception.code, 'S_INPUT')
                    continue
                report = request('run', **args)['observation']
                if row.get('trap'):
                    self.assertEqual(report, {'status': 'err', 'result': None})
                    continue
                tag, *payload = row['words']
                if entry in ('direct', 'via', 'repeated'):
                    kind = ('Err', 'Ok')[tag]
                    if not tag:
                        payload = []  # No active fields in Triple.Err.
                else:
                    kind = ('Ok', 'Err')[tag]
                self.assertEqual(report, {'status': 'ok', 'result': {'tag': kind, 'payload': payload}})

    def test_union_of_vacant_slots_binds_only_the_selected_prefix(self):
        # Share the first min(yes, no) slots between the exits.
        for yes in range(4):
            for no in range(4):
                slots = ' '.join(n + '?:word' for n in 'abc'[:max(yes, no)])
                exits, blocks, arms = [], [], []
                for kind, count, start in [('ok', yes, 1), ('err', no, 4)]:
                    names = 'abc'[:count]
                    exits.append(kind + ' = ' + ' '.join(names))
                    blocks.append('do_' + kind + ':')
                    blocks.extend(f'  set {n} {start + i}' for i, n in enumerate(names))
                    blocks.append('  return ' + kind)
                    pattern = kind + ('(' + ', '.join(names) + ')' if names else '')
                    value = ('0', 'a', 'a * 10 + b', 'a * 100 + b * 10 + c')[count]
                    arms.append(f'    {pattern} => return {value}')
                source = '\n'.join([
                    f'proc choose in key:word {slots} {" ".join(exits)}',
                    '  eq key 0 -> do_ok do_err', *blocks, 'end',
                    'pub fn bind(key:word):word', '  match try choose(key)', *arms, ''])
                for key, answer in [(0, (0, 1, 12, 123)[yes]), (1, (0, 4, 45, 456)[no])]:
                    with self.subTest(yes=yes, no=no, key=key):
                        report = request('run', path='<source>', source=source, entry='bind', inputs=[key])
                        self.assertEqual(report['observation'], {'status': 'ok', 'result': answer})

    def test_zero_argument_worker_can_refuse(self):
        source = """proc probe in - ok - err -
  return err
end
pub fn check():bool
  if try probe() return true
  return false
"""
        report = request('run', path='<source>', source=source, entry='check', inputs=[])
        self.assertEqual(report['observation'], {'status': 'ok', 'result': False})

    def test_unused_field_still_requires_a_binding_and_a_live_slot(self):
        source = """proc pair in a?:word b?:word ok = a b err =
  set a 1
  set b 2
  return ok
end
pub fn select():word
  match try pair()
    ok(x, _) => return x
    err => return 0
"""
        for remove, reason in [('  set b 2\n', 'definitely live'), (', _', 'binding for each field')]:
            with self.subTest(remove=remove), self.assertRaisesRegex(Diagnostic, reason):
                request('run', path='<source>', source=source.replace(remove, ''), entry='select', inputs=[])
