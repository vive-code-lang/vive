"""Call checked Surface workers with distinct incoming buffers and spans."""
import ctypes
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, check


ROOT = Path(__file__).resolve().parents[3]
NATIVE = ROOT/'core/.lake/build/bin/nativeC'
SOURCE = '''module transfer;
pub domain Word=0..18446744073709551615;
copy(edit dst:Bytes,view src:Bytes)->Word {
    dst[0] = Word(src[0]); return Word(dst[0]);
}
pub transfer(edit dst:Bytes,view src:Bytes,i:Word,j:Word)->Word {
    return copy(dst[i..j],src[i..j]);
}
pair(view left:Words,view right:Words)->Word {
    return Word(left[0]) + Word(right[0]);
}
pub sum_ranges(view left:Words,view right:Words,i:Word,j:Word)->Word {
    return pair(left[i..j],right[i..j]);
}
'''


class MultipleViewRoots(unittest.TestCase):
    def test_ranges_keep_origins_and_refuse_before_changes(self):
        word = ctypes.c_uint64
        with tempfile.TemporaryDirectory() as directory:
            area = Path(directory)
            source = area/'transfer.vive'
            source.write_text(SOURCE)
            for entry, element in [('transfer', ctypes.c_ubyte), ('sum_ranges', word)]:
                with self.subTest(entry=entry):
                    c = area/(entry+'.c')
                    c.write_bytes(subprocess.check_output([NATIVE,'export',source,entry,'vive_worker']))
                    library = area/(entry+'.so')
                    subprocess.run(['clang','-std=c11','-shared','-fPIC','-I',ROOT/'core/runtime',c,'-o',library],check=True)
                    worker = ctypes.CDLL(str(library)).vive_worker
                    buf = ctypes.POINTER(element)
                    worker.argtypes = [buf,ctypes.c_size_t,buf,ctypes.c_size_t,word,word,ctypes.POINTER(word)]
                    worker.restype = ctypes.c_bool
                    left = (element*3)(1,2,3)
                    right = (element*3)(10,20,30)
                    result = word(999)
                    self.assertFalse(worker(left,3,right,1,1,3,ctypes.byref(result)))
                    self.assertEqual((list(left),result.value),([1,2,3],999))
                    self.assertTrue(worker(left,3,right,3,1,3,ctypes.byref(result)))
                    self.assertEqual(list(right),[10,20,30])
                    self.assertEqual((list(left),result.value),
                                     ([1,20,3],20) if entry=='transfer' else ([1,2,3],22))

    def test_whole_root_alias_uses_the_callee_permissions(self):
        same = SOURCE + 'pub alias(edit buf:Bytes)->Word {return copy(buf,buf);}'
        with self.assertRaises(Diagnostic) as refused:
            check(same, source_profile='readonly-bytes')
        self.assertEqual(refused.exception.code, 'S_VIEW')
        check('module sharing; domain Word=0..18446744073709551615; eq(view a:Bytes,view b:Bytes)->Bool {return Word(a.len) == Word(b.len);} '
              'pub twice(view buf:Bytes)->Bool {return eq(buf,buf);}', source_profile='readonly-bytes')
