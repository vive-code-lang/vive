"""Reject unrepresentable object layouts, generic instances and zero values."""
from pathlib import Path
import subprocess
import tempfile

from check import GENERIC, VIVE


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        invalid = Path(tmp) / 'invalid.vive'
        for old, new in [('cells<owner,i16>', 'cells<i16,owner>'),
                         ('accepts<u8>', 'accepts<owner>'), ('visit<u16>', 'visit<owner>')]:
            invalid.write_text(GENERIC.read_text().replace(old, new))
            error = subprocess.run([VIVE, 'check', invalid], capture_output=True, text=True)
            assert error.returncode == 1 and "'owner' has no C object representation" in error.stderr, error.stderr
        for declaration in ['record R repr C item:owner', 'record R align 3 item:u16',
                            'record R bins:array<range<1,99>,2>\nfn init() -> row:R\n  return R(..0)',
                            'record R item:box<word>\nfn init() -> row:R\n  return ..0',
                            'variant R = Full x:range<1,99> | Empty derive zero',
                            'fn bad() -> n:word => sizeof<view<bytes>>()',
                            'record R children:array<R,2>', 'type Bad = array<i16,0>',
                            'record Cell<T> repr C x:T\nrecord R members:slots<Cell<owner>>']:
            invalid.write_text(declaration + '\n')
            assert subprocess.run([VIVE, 'check', invalid], capture_output=True).returncode == 1, declaration
