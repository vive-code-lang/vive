"""Update local record fields without changing earlier snapshots."""
import json
from pathlib import Path
import unittest

from surface.tools.native_frontend import Diagnostic, request

HERE = Path(__file__).resolve().parents[1] / 'records/field-replacement'
SOURCE = HERE / 'updates.vive'


def signed(word):
    n = int(word)
    return n - 2**64 if n >= 2**63 else n


def pair(words):
    return dict(left=signed(words[0]), right=signed(words[1]))


def state(words):
    return dict(pair=pair(words), raw=words[2], ready=bool(words[3]))


def result(tag, fields):
    return dict(tag=tag, payload=fields)


class RecordFieldReplacement(unittest.TestCase):
    def test_record_snapshots_and_arithmetic_intermediates(self):
        for row in json.loads((HERE / 'CASES.json').read_text())['cases']:
            with self.subTest(case=row['id']):
                entry, words = row['entry'], row['physical_inputs']
                target = row['expected'].get('logical')
                if entry in ('scalar', 'counted'):
                    inputs = [pair(words), words[2]]
                    value = pair(target) if target else None
                elif entry in ('swap', 'boolean', 'helper'):
                    inputs = [state(words), *words[4:]]
                    value = state(target)
                elif entry == 'matched':
                    arg = result('Err', [words[1]]) if words[0] else result('Ok', [pair(words[1:])])
                    inputs = [arg, words[3]]
                    kind, fields = target['tag'], target['payloads']
                    value = result(kind, [pair(fields[0])] if kind == 'Ok' else fields)
                else:
                    inputs = [dict(value=words[0], ready=bool(words[1]))]
                    value = target
                observed = request('run', path=SOURCE, entry=entry, inputs=inputs)['observation']
                expected = 'ok' if row['expected']['status'] == 'ok' else 'err'
                self.assertEqual(observed, dict(status=expected, result=value))

    def test_nested_update_needs_write_access_and_the_declared_type(self):
        source = '''pub record Row ready:bool value:u8 derive copy forget
pub record Group row:Row derive copy forget
pub fn flip(val g:Group):Group
  g.row.ready = !g.row.ready
  return g
'''
        args = dict(path='<source>', entry='flip', inputs=[{'row': {'ready': False, 'value': 5}}])
        observed = request('run', source=source, **args)['observation']
        self.assertEqual(observed, dict(status='ok', result=dict(row=dict(ready=True, value=5))))
        for old, new in [('val g', 'g'), ('!g.row.ready', 'g.row.value'), ('g.row.ready =', 'g.row.missing =')]:
            with self.subTest(new=new), self.assertRaises(Diagnostic):
                request('run', source=source.replace(old, new), **args)
