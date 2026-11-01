"""Original header expectations stay independent, complete and strictly decoded."""
import importlib
import json
from pathlib import Path
import struct
import unittest

tape=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.tape')
HERE=Path(__file__).parents[1]/'libraries/borrowed-bytes/av1'


class AV1HeaderTape(unittest.TestCase):
    def test_original_tape_keeps_all_decisions_and_partial_header_successes(self):
        data=(HERE/'headers.bin').read_bytes()
        self.assertEqual(len(data),98313)
        self.assertEqual(tape.summary(tape.decode(data)),dict(cases=4381,unique_headers=1886,
            accepted=1574,refused=2807,accepted_span_beyond_input=1142))

    def test_malformed_or_incomplete_expectation_tapes_refuse(self):
        row=struct.pack('<6I',1,2,1,5,3,1)+bytes.fromhex('0a03')
        self.assertEqual(tape.decode(row),[dict(bytes=[10,3],ok=True,words=[5,3,1])])
        for data in (b'',row[:2],row[:-1],row+b'x',struct.pack('<I',100001),
                struct.pack('<6I',1,2,2,5,3,1)+bytes.fromhex('0a03'),
                struct.pack('<6I',1,2,1,5,3,16)+bytes.fromhex('0a03')):
            with self.subTest(data=data[:24]),self.assertRaises(ValueError):tape.decode(data)

    def test_frozen_header_and_window_holds_keep_distinct_failures(self):
        data=json.loads((HERE/'header-cases.json').read_text())
        self.assertEqual(len(data['headers']),24)
        self.assertEqual(len(data['windows']),12)
        for key in ('headers','windows'):
            self.assertEqual(len({r['id'] for r in data[key]}),len(data[key]))
            for row in data[key]:bytes.fromhex(row['hex'])
        headers={r['id']:r for r in data['headers']}
        self.assertEqual(headers['payload-not-arrived']['words'],[5,3,1])
        self.assertEqual(headers['eighth-continuation-kept']['words'],[9,0,1])
        windows={r['id']:r for r in data['windows']}
        self.assertEqual(windows['empty-at-end']['words'],[0,0,0,0])
        self.assertTrue(windows['inverted']['trap'])


if __name__=='__main__':unittest.main()
