"""Physical stream controls for the opt-in binary process transport."""
import subprocess
import sys
import unittest

from surface.tests.cross_layer.processes import run_process


class ProcessBytes(unittest.TestCase):
    def test_binary_roundtrip_preserves_crlf_nul_and_non_utf8(self):
        raw = b'first\r\nsecond\x00\xff\n'
        code = 'import os; data=os.read(0,1024); os.write(1,data); os.write(2,b"\\xff\\r\\n")'
        result = run_process([sys.executable, '-B', '-c', code], stdin=raw, binary=True, timeout=5)
        self.assertEqual((result.returncode, result.stdout, result.stderr), (0, raw, b'\xff\r\n'))

    def test_default_text_transport_keeps_its_existing_newline_behavior(self):
        code = 'import os; os.write(1,b"one\\r\\ntwo\\n")'
        result = run_process([sys.executable, '-B', '-c', code], timeout=5)
        self.assertIs(type(result.stdout), str)
        self.assertEqual((result.returncode, result.stdout, result.stderr), (0, 'one\ntwo\n', ''))

    def test_timeout_preserves_partial_binary_streams(self):
        code = 'import os,time; os.read(0,1); os.write(1,b"\\xff\\r\\n"); os.write(2,b"\\x00\\r\\n"); time.sleep(30)'
        with self.assertRaises(subprocess.TimeoutExpired) as caught:
            run_process([sys.executable, '-B', '-c', code], stdin=b'x', binary=True, timeout=1)
        self.assertEqual(caught.exception.output, b'\xff\r\n')
        self.assertEqual(caught.exception.stderr, b'\x00\r\n')


if __name__ == '__main__':
    unittest.main()
