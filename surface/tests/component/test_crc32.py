"""Compare the checked CRC worker with the original observations and zlib."""
import json
import zlib

from surface.tests.fixtures.byte_crc import ALGORITHM, CASES, ByteCRC
from surface.tests.native import Diagnostic, request


class CRC32(ByteCRC):
    def run_crc(self, entry, data, *positions):
        return request('run', path=self.crc, entry=entry,
                       inputs=['hex:' + data.hex(), *positions])['observation']

    def test_all_frozen_windows_and_the_independent_crc_oracle(self):
        tape = json.loads((ALGORITHM / 'ORACLE.json').read_text())['observations']
        oracle = {row['id']: row['crc_decimal'] for row in tape}
        for row in CASES['lawful_window_cases']:
            with self.subTest(case=row['id']):
                data = bytes.fromhex(row['hex'])
                actual = self.run_crc(row['entry'], data, *row['inputs'])
                if row['expected']['status'] == 'trap':
                    self.assertEqual(actual, dict(status='err', result=None))
                    continue
                window = data[slice(*row['inputs'])] if row['inputs'] else data
                value = zlib.crc32(window)
                self.assertEqual(value, oracle[row['id']])
                self.assertEqual(actual, dict(status='ok', result=dict(tag='Ok', payload=[value])))

    def test_every_octet_in_both_orders(self):
        data = bytes(range(256))
        for selected in (data, data[::-1]):
            actual = self.run_crc('window', b'\xff' + selected + b'\x00', 1, 257)
            self.assertEqual(actual, dict(status='ok', result=dict(tag='Ok', payload=[zlib.crc32(selected)])))

    def test_invalid_provider_payloads_refuse_the_outer_call(self):
        for size, first in [(1, 256), (2, 97), (2**32, 97)]:
            with self.subTest(size=size, first=first):
                self.reader.write_text(f'pub fn read_size(input:bytes):word => {size}\n'
                                       f'pub fn read_first(input:bytes):word => {first}\n')
                self.assertEqual(self.run_crc('whole', b'a'), dict(status='err', result=None))

    def test_count_does_not_truncate_a_large_host_input(self):
        with self.assertRaisesRegex(Diagnostic, 'S_INPUT'):
            self.run_crc('window', b'a', 0, 2**32)
