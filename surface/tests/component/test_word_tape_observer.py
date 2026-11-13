"""Independent C faults must be detected by the readonly word-tape consumer."""
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.cross_layer.word_tape import Entry, observe


class WordTapeObserver(unittest.TestCase):
    def check(self, body, words):
        with tempfile.TemporaryDirectory(prefix='vive-word-observer-') as directory:
            root = Path(directory)
            unit, library = root/'worker.c', root/'worker.so'
            unit.write_text('#include <stdbool.h>\n#include <stdint.h>\n#include <stddef.h>\n'
                'bool vive_word_tape(const uint64_t *input,size_t count,uint64_t key,'
                'uint64_t *tag,uint64_t *first,uint64_t *last) {'+body+'}\n')
            subprocess.run(['gcc','-std=c11','-O0','-fPIC','-shared',unit,'-o',library],check=True,
                           capture_output=True)
            entry = Entry('control',3,[dict(id='literal',backing=[99,7,88],begin=1,end=2,
                                          inputs=[7],words=words)])
            return observe(library,entry)

    def test_literal_good_control_is_observed(self):
        result=self.check('*tag=1;*first=0;*last=1;return true;',[1,0,1])
        self.assertEqual(result[0]['raw_outputs'],[1,0,1])

    def test_wrong_final_result_word_is_detected(self):
        with self.assertRaises(ValueError):
            self.check('*tag=1;*first=0;*last=2;return true;',[1,0,1])

    def test_readonly_write_outside_selected_span_is_detected(self):
        with self.assertRaises(ValueError):
            self.check('((uint64_t*)input)[count]=0;*tag=1;*first=0;*last=1;return true;',[1,0,1])

    def test_trap_result_publication_is_detected(self):
        with self.assertRaises(ValueError):
            self.check('*last=0;return false;',None)


if __name__=='__main__':
    unittest.main()
