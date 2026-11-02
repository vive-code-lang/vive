import sys
import tempfile
import unittest
from pathlib import Path

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from run import execute


class ProductProcessTests(unittest.TestCase):
    def test_memory_and_cpu_belong_to_each_process(self):
        with tempfile.TemporaryDirectory() as tmp:
            out=Path(tmp)/'output'
            big=execute([sys.executable,'-I','-S','-c','x=bytearray(48*1024*1024); print(len(x))'],out)
            small=execute([sys.executable,'-I','-S','-c','print(7)'],out)
            self.assertGreater(big['max_rss_bytes'],small['max_rss_bytes']+16*1024*1024)
            self.assertEqual(small['child_cpu_ns'],small['user_ns']+small['system_ns'])
            self.assertEqual(out.read_bytes(),b'7\n')


if __name__=='__main__':
    unittest.main()
