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
                 'pub domain Count = 0..=255\nfn raw<T:integer>(x:T):word => x.bits\n'
                 'pub fn bad(c:Count):word => raw(c)?',
                 'pub domain Count = 0..=255\nfn width<T:integer>():word => T.bit_width\n'
                 'fn read<T:integer>(x:T):word => width<T>()?\n'
                 'pub fn bad(c:Count):word => read(c)?',
                 'record Counts bit_width:word\n'
                 'fn bad<T:integer>(x:T, T:Counts):word => x.bits[..T.bit_width]',
                 'type Bad = range<0,256,u8>', 'pub fn bad(x:i16):i8 => x',
                 'type T = u8\nfn pass<T>(take x:T):T => move x\n'
                 'pub fn bad(val x:i64):u16 => pass(move x)?',
                 'pub fn bad():u8 => i64(257).bits',
                 'pub fn bad():u8 => i64(257).bits[..64]',
                 'domain Step = -3..=31\npub fn bad(x:Step):u8 => u8.from_bits(x)',
                 'domain Step = -3..=31\npub fn bad():u8\n'
                 '  static x := u8.from_bits(Step(-1))\n  return x',
                 'pub fn bad():i8 => u8.max',
                 'pub fn bad(x:i16):word => x', 'pub fn bad(x:u8):i8 => x',
                 'pub fn bad(x:word):word => x in [1, -1]',
                 'pub fn bad(x:i8):word => x in [128]',
                 'pub fn bad(a:i8, b:u8):i16 => min(a, b)',
                 'pub fn bad(a:u64, b:i64):i64 => max(a, b)',
                 'pub fn bad(a:u8, b:i8):bool => a < b',
                 'pub fn bad(a:u8, b:i8):i16 => a + b',
                 'pub fn bad(a:u8, b:i16):i16 => a + b',
                 'pub fn bad(a:word, b:u64):word => a +% b',
                 'pub fn bad(a:u8, b:f32):word => a << b',
                 'domain Count = 0..=255\npub fn bad():word\n'
                 '  static n := Count(1) << 2\n  return word(n)',
                 'domain Octet = u8\npub fn bad():word\n'
                 '  static n := Octet(1) + u8(1)\n  return word(n)',
                 'type T = u8\nfn get<T:integer>():word\n'
                 '  static n := T.max\n  return n\npub fn bad():word => get<u16>()?',
                 'type max = u8\npub fn bad():word\n'
                 '  static n := `max`(1, 2)\n  return word(n)',
                 'record Row id:word derive copy forget\nrecord Col id:word derive copy forget\n'
                 'pub fn bad(row:Row, col:Col):bool => row == col',
                 'pub fn bad():i8 => 128', 'pub fn bad(x:range<0,9>):range<0,9> => x +% 1']:
        example.write_text(text + '\n')
        check = subprocess.run([VIVE, 'check', example], capture_output=True)
        assert check.returncode == 1, text


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        invalid_inputs(Path(tmp))
