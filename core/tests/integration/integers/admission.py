"""Check integer source errors and signed command-line input."""
from pathlib import Path
import subprocess
import tempfile

from check import HERE, SOURCE, VIVE


def invalid_inputs(root):
    example = root / 'invalid.vive'
    # The carrier can add 2, but the restricted destination cannot store 2.
    text = (HERE / 'generic.vive').read_text().replace('x + 2', '2')
    example.write_text(text)
    check = subprocess.run([VIVE, 'check', example], capture_output=True)
    assert check.returncode == 1 and b"'2' is outside" in check.stderr
    # The sign must have a magnitude in both source and command-line input.
    argument = subprocess.run([VIVE, 'run', SOURCE, 'difference', '-', '1'], capture_output=True)
    assert argument.returncode == 1 and b'expected a decimal' in argument.stderr
    for text in ['proc bad in x?:range<-,1> ok x err -\n  int.set x 0\n  return ok\nend',
                 'proc bad in x?:i16 ok x err -\n  int.set x -\n  return ok\nend',
                 'fn id<T:integer>(x:T):T => x\n'
                 'pub fn bad(flag:bool):bool => id(flag)?',
                 'type Bad = range<0,256,u8>', 'fn bad(x:i16) -> y:i8 = x',
                 'type T = u8\nprivate fn pass<T>(take x:T) -> y:T = move x\n'
                 'fn bad(val x:i64) -> out:u16 = pass(move x)?',
                 'fn bad() -> y:i8 = u8.max',
                 'fn bad(x:i16) -> y:word = x', 'fn bad(x:u8) -> y:i8 = x',
                 'fn bad(x:word) -> r:word = x in [1 -1]',
                 'fn bad(x:i8) -> r:word = x in "A"',
                 'fn bad(a:i8, b:u8) -> result:i16 = min(a b)',
                 'fn bad(a:u64, b:i64) -> result:i64 = max(a b)',
                 'fn bad(a:u8, b:i8) -> result:bool = a < b',
                 'fn bad(a:u8, b:i8) -> result:i16 = a + b',
                 'pub fn bad(a:u8, b:i16):i16 => a + b',
                 'pub fn bad(a:word, b:u64):word => a +% b',
                 'fn bad(a:u8, b:f32) -> result:word = a << b',
                 'record Row id:word derive copy forget\nrecord Col id:word derive copy forget\n'
                 'fn bad(row:Row, col:Col) -> result:bool = row == col',
                 'fn bad() -> y:i8 = 128', 'fn bad(x:range<0,9>) -> y:range<0,9> = x +% 1']:
        example.write_text(text + '\n')
        check = subprocess.run([VIVE, 'check', example], capture_output=True)
        assert check.returncode == 1, text


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        invalid_inputs(Path(tmp))
