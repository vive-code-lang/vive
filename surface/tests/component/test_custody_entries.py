"""Compare checked instruction entries with the independent reader-custody oracle."""
import unittest

from surface.tests.component.custody_support import CLIENT, ORACLE
from surface.tests.fixtures.scope_recovery import inspect
from surface.tools.native_frontend import Diagnostic, request

HEADS = {
    'open-err': 'return Err(Code(opened))',
    'open-ok': 'total:Total := 0',
    'count-preheader': 'for i in 0..word(limit)',
    'shadow-continue': 'continue',
    'read-err-retained': 'cause := Code(data)',
    'read-ok-retained': 'total += Total(Byte(data))',
    'close-ok-consumed': 'Ok(_) => return Ok(total)',
    'close-err-consumed': 'Err(code) => return Err(code)',
    'idle-while-continue': 'continue',
    'idle-return': 'return Ok(0)',
    'relay-return': 'return Ok(0)',
}


class CustodyEntries(unittest.TestCase):
    def test_statement_entries_preserve_custody_and_return_obligations(self):
        lines = CLIENT.read_text().splitlines()
        for row in ORACLE['accepted']:
            with self.subTest(case=row['id']):
                selection = row['select']
                entry = ORACLE['selections'][selection]['function']
                start = next(i for i, line in enumerate(lines) if f'fn {entry}(' in line)
                offset = next(i for i in range(start, len(lines)) if lines[i].strip() == HEADS[selection])
                site = inspect(CLIENT, offset + 1, entry=entry)[0]
                if selection == 'idle-while-continue':
                    self.assertFalse(site['reachable'])
                    self.assertIsNone(site['slots'])
                    self.assertEqual(site['owners'], row['live'])
                    continue
                readers = [s for s in site['slots'] if s['type'].endswith('Reader') and s['name'] in site['owners']]
                self.assertEqual([s['sourceName'] for s in readers],
                                 [ORACLE['bindings'][key]['name'] for key in row['live']])
                for reader, key in zip(readers, row['live']):
                    required = key in row.get('function_return_requires', [])
                    self.assertEqual(reader['requiredLive'], dict(ok=required, err=required))

    def test_inspection_refuses_an_invalid_edge_or_unselected_helper(self):
        source = CLIENT.read_text()
        retained = '''
fn reject(take owner:Reader) -> data:word ! owner data
  fail owner,0
'''
        for before, after, extra, message in [
            ('h:Code := 0', 'invoke p.close_reader(h,extra) either\n        h:Code := 0', '',
             "different ownership states for 'h'"),
            ('on fail invoke p.close_reader', 'on fail invoke reject', retained,
             "different ownership states for 'h'"),
            ('  return Ok(0)\n\nfn relay', '  return missing\n\nfn relay', '', "unknown place 'missing'"),
            ('fn relay(edit h:Reader):Reply', 'fn relay(edit h:Reader):Reply\n  closed := close(move h)?', '',
             "'h' is not definitely live"),
        ]:
            with self.subTest(change=after), self.assertRaisesRegex(Diagnostic, message):
                request('check', path=CLIENT, source=source.replace(before, after) + extra)


if __name__ == '__main__':
    unittest.main()
