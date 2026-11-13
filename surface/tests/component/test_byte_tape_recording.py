"""Exercise recorded byte observations against independently authored native faults."""
from contextlib import contextmanager
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from surface.tests.cross_layer import byte_tape


@unittest.skipUnless(shutil.which('cc'), 'requires a C compiler')
class ByteTapeRecording(unittest.TestCase):
    @contextmanager
    def library(self, body):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root/'observer.c'
            source.write_text('#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n'
                'bool vive_byte_tape(const uint8_t *input,size_t count,uint64_t *output){'+body+'}\n')
            library = root/'observer.so'
            subprocess.run(['cc','-shared','-fPIC',str(source),'-o',str(library)],
                           check=True,capture_output=True)
            yield library

    def test_saved_success_and_trap_observations_preserve_legacy_behavior(self):
        for words, body in [((3,), '*output=count;return true;'), (None, 'return false;')]:
            entry = byte_tape.Entry('run', False, 1,
                [byte_tape.Case('literal', b'abc', (), words, b'abc')])
            report = {'native': []}
            with self.subTest(words=words), self.library(body) as library:
                self.assertIsNone(byte_tape.observe(library, entry, ('inline','O0')))
                byte_tape.observe(library, entry, ('inline','O0'), report=report)
            row, = report['native']
            self.assertEqual(row['ok'], words is not None)
            self.assertEqual(row['raw_outputs'], [3] if words else [0xeb0900febcfd0000])
            self.assertEqual(row['backing'], list(b'Geabc\xde\xad$'))
            self.assertEqual(row['raw_outputs'], row['expected']['raw_outputs'])

    def test_actual_native_faults_are_recorded_before_rejection(self):
        entry = byte_tape.Entry('run', False, 1,
            [byte_tape.Case('literal', b'abc', (), (3,), b'abc')])
        for body in ['*output=4;return true;', '*output=3;return false;',
                     '*output=3;((uint8_t*)input)[-1]=0;return true;']:
            report = {'native': []}
            with self.subTest(body=body), self.library(body) as library:
                with self.assertRaises(ValueError):
                    byte_tape.observe(library, entry, ('shared','O3'), report=report)
            row, = report['native']
            self.assertNotEqual((row['ok'],row['raw_outputs'],row['backing']),
                (row['expected']['ok'],row['expected']['raw_outputs'],row['expected']['backing']))


if __name__ == '__main__':
    unittest.main()
