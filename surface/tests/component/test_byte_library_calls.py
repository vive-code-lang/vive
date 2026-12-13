"""Borrowed AV1 headers separate invalid windows from ordinary header refusal."""
import json
import unittest

from surface.tests.fixtures.providers import BYTE_HERE as HERE
from surface.tests.native import Diagnostic, load, request
from surface.tools.json_wire import encode

SOURCE = HERE / 'typed.vive'
CASES = json.loads((HERE / 'header-cases.json').read_text())


class ByteLibraryCalls(unittest.TestCase):
    def test_header_fields_survive_forwarding_and_repeated_calls(self):
        for row in CASES['headers']:
            for entry in ('header', 'via', 'ignore', 'repeated'):
                with self.subTest(case=row['id'], entry=entry):
                    inputs = ['hex:' + row['hex']]
                    actual = request('run', path=SOURCE, entry=entry, inputs=inputs)['observation']
                    words = row.get('words', [])
                    if entry == 'ignore':
                        words = words[:1] if row['ok'] else [0]
                    reply = dict(tag='Ok' if row['ok'] else 'Err', payload=words)
                    self.assertEqual(actual, dict(status='ok', result=reply))

    def test_windows_do_not_read_the_parent_suffix(self):
        for row in CASES['windows']:
            with self.subTest(case=row['id']):
                positions = row['first'], row['end']
                args = dict(path=SOURCE, entry='window', inputs=['hex:' + row['hex'], *encode(positions)])
                if max(positions) > 0xffffffff:
                    self.assertTrue(row['trap'])
                    with self.assertRaisesRegex(Diagnostic, 'S_INPUT'):
                        request('run', **args)
                    continue
                actual = request('run', **args)['observation']
                if row.get('trap'):
                    self.assertEqual(actual, dict(status='err', result=None))
                else:
                    tag, *fields = row['words']
                    value = dict(tag=['Err', 'Ok'][tag], payload=fields if tag else [])
                    self.assertEqual(actual, dict(status='ok', result=value))

    def test_a_provider_cannot_reinterpret_the_view_as_a_word_or_mutable_storage(self):
        source = SOURCE.read_text()
        calls = [
            'pub fn bad_word(input:word):Header => header(input)?',
            'pub fn cast(input:bytes):word => word(input)?',
            'pub fn grant(input:bytes):mutbytes => input',
            'pub fn write(input:bytes)\n  input[0] = 1',
        ]
        for call in calls:
            with self.subTest(call=call), self.assertRaises(Diagnostic):
                load(SOURCE, source=source + '\n' + call + '\n')
        altered = source.replace('fn av1_sized_obu_header(input:bytes)',
                                 'fn av1_sized_obu_header(edit input:mutbytes)')
        with self.assertRaisesRegex(Diagnostic, 'mutbytes'):
            load(SOURCE, source=altered)

    def test_named_input_reports_a_misspelled_role(self):
        source = SOURCE.read_text().replace('av1.header(input)?', 'av1.header(source: input)?')
        with self.assertRaisesRegex(Diagnostic, "'input'"):
            load(SOURCE, source=source)


if __name__ == '__main__':
    unittest.main()
