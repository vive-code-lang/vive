"""Exercise bounded bit fields, fragmented unary codes, and transactional refusal."""
import argparse
import ctypes as C
import os
from pathlib import Path
import subprocess
import tempfile

CORE = Path(__file__).resolve().parents[2]
WORD = C.c_uint64
PROBE = '''
import std.bit_reader (bits_unary_continue, bits_unary_bounded, bits_read_bounded, bits_peek_u8)

pub fn peek(src:bytes, pos width:word) -> complete value:word
  match try bits_peek_u8(src, pos, width)
    ok(field) => return 1, field
    err(prefix) => return 0, prefix

pub proc observe in src:bytes pos:word maximum:word zeros:word status?:word cursor?:word count?:word ok = status cursor count err =
  locals ready:word
  call bits_unary_continue src pos maximum zeros ready -> accepted refused
accepted:
  set status ready
  jump done
refused:
  set status 2
done:
  set cursor pos
  set count zeros
  return ok
end
pub proc bounded in src:bytes pos:word maximum:word out?:word value?:word ok = out value err =
  locals result:word
  call bits_unary_bounded src pos maximum result -> accepted refused
accepted:
  set value result
  jump done
refused:
  set value 0xffffffffffffffff
done:
  set out pos
  return ok
end
pub proc field in src:bytes pos:word limit:word width:word status?:word cursor?:word value?:word ok = status cursor value err =
  locals raw:word
  call bits_read_bounded src pos limit width raw -> accepted refused
accepted:
  set status 1
  set value raw
  jump done
refused:
  set status 0
  set value 0
done:
  set cursor pos
  return ok
end
'''


LEAN = r"""
import Vive.Compiler.Load
import Vive.Core.Run
open Vive.Core

def main (args : List String) : IO Unit := do
  let dir : System.FilePath := args[0]!
  let program ← Vive.Compiler.load (dir / "probe.vive")
  for line in (← IO.FS.readFile (dir / "cases")).splitOn "\n" do
    let fields := line.splitOn " "
    let some (index :: name :: values) := some fields | throw (IO.userError "case fields")
    let some words := values.mapM String.toNat? | throw (IO.userError line)
    let count := if name == "bounded" || name == "peek" then 2 else 3
    let src ← IO.FS.readBinFile (dir / index)
    let inputs := [.bytes src] ++ (words.take count).map (fun w => HostInput.word w.toUInt64)
    let (r, _) ← IO.ofExcept <| runHostObserved program name inputs 1000 {}
    unless r.ok && r.fault.isNone && r.allocationsAttempted == 0 &&
        r.outputs.map (fun x => x.2.toNat) == words.drop count do
      throw (IO.userError s!"{line}: {repr r}")
"""


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--native-c', type=Path, default=CORE/'.lake/build/bin/nativeC')
    ap.add_argument('--lake', type=Path, help='Replay the same independently checked observations in Lean.')
    args = ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='vive-bit-prefix-') as task:
        tmp = Path(task).resolve()
        probe = tmp/'probe.vive'
        probe.write_text(PROBE)
        srcs = []
        for name in ('observe', 'bounded', 'field', 'peek'):
            src = tmp/(name + '.c')
            with src.open('wb') as out:
                subprocess.run([args.native_c.resolve(), 'export', probe, name, 'vive_'+name], stdout=out, check=True)
            srcs.append(src)
        shared = tmp/'reader.so'
        subprocess.run([os.environ.get('CC', 'cc'), '-O2', '-shared', '-fPIC', '-I', CORE/'runtime',
                        *srcs, '-o', shared], check=True)
        lib = C.CDLL(str(shared))
        cases = []

        def call(name, data, *args):
            n = 2 if name in ('bounded', 'peek') else 3
            fn = getattr(lib, 'vive_'+name)
            fn.argtypes = [C.c_void_p, C.c_size_t, *([WORD]*len(args)), *([C.POINTER(WORD)]*n)]
            fn.restype = C.c_bool
            outs = [WORD(0xdedadabc) for _ in range(n)]
            assert fn(data, len(data), *args, *[C.byref(w) for w in outs])
            result = tuple(w.value for w in outs)
            index = str(len(cases))
            (tmp/index).write_bytes(data)
            cases.append(' '.join(map(str, [index, name, *args, *result])))
            return result

        # An incomplete peek publishes the available prefix on the refusal exit.
        assert call('peek', b'\x0b\xc0', 4, 6) == (1, 0b101111)
        assert call('peek', b'\x0b', 4, 6) == (0, 0b101100)
        assert call('peek', b'\x0b', 7, 1) == (1, 1)
        assert call('peek', b'\x0b', 8, 1) == (0, 0)
        # 00 04 has thirteen zero bits and a one at bit 13.
        for maximum in (12, 13, 14):
            status, pos, count = call('observe', b'\0', 0, maximum, 0)
            assert (status, pos, count) == (0, 8, 8)
            got = call('observe', b'\0\x04', pos, maximum, count)
            assert got == ((1, 14, 13) if maximum >= 13 else (2, 8, 8))
            bounded = call('bounded', b'\0\x04', 0, maximum)
            assert bounded == ((14, 13) if maximum >= 13 else (0, 2**64-1))
        assert call('bounded', b'\0', 0, 13) == (0, 2**64-1)
        assert call('observe', b'\0', 3, 12, 4) == (0, 8, 9)
        assert call('observe', b'\0\x80', 8, 9, 9) == (1, 9, 9)
        assert call('observe', b'\0\0', 8, 9, 9) == (2, 8, 9)
        assert call('observe', b'\x80', 0, 0, 1) == (2, 0, 1)
        assert call('observe', b'', 0, 0, 0) == (0, 0, 0)
        assert call('observe', b'', 2**64-1, 4, 0) == (0, 2**64-1, 0)
        assert call('observe', b'\0\x20', 1, 2**64-1, 0) == (1, 11, 9)
        # A set bit straddles the first masked byte, whole-word groups and
        # their tail. Refusal must roll back the initial count as well as pos.
        for n in (7, 8, 9, 15, 16, 17):
            data = bytes(n) + b'\x20'
            for pos in (1, 7, 8):
                seed = 5
                bit = 8*n + 2
                bound = seed + bit - pos
                assert call('observe', data, pos, bound, seed) == (1, bit+1, bound)
                assert call('observe', data, pos, bound-1, seed) == (2, pos, seed)
                assert call('observe', data[:-1], pos, bound, seed) == (0, 8*n, seed+8*n-pos)
        data = bytes.fromhex('d33a085aed17091f47')
        bits = ''.join(f'{b:08b}' for b in data)
        # Cross byte boundaries, the logical limit inside a byte, full words,
        # logical end beyond the supplied physical fragment and u64 overflow.
        for pos, limit, width in ((3, 12, 9), (3, 11, 9), (4, 68, 64),
                                 (0, 72, 65), (71, 80, 2), (72, 72, 0),
                                 (73, 80, 0), (8, 7, 0), (0, 2**64-1, 8),
                                 (2**64-1, 2**64-1, 1), (0, 0, 0)):
            ok = width <= 64 and pos + width <= min(limit, len(bits))
            val = int(bits[pos:pos+width] or '0', 2) if ok else 0
            assert call('field', data, pos, limit, width) == (ok, pos+width if ok else pos, val)
        # Short, exactly one word, and a field which reaches the ninth byte.
        for n in range(1, 10):
            width = min(64, 8*n - 5)
            expected = int(bits[5:5+width], 2)
            assert call('field', data[:n], 5, 8*n, width) == (1, 5+width, expected)
        if args.lake:
            (tmp/'cases').write_text('\n'.join(cases))
            lean = tmp/'Unary.lean'
            lean.write_text(LEAN)
            subprocess.run([args.lake.resolve(), 'env', 'lean', '--run', lean, tmp], cwd=CORE, check=True,
                           env={**os.environ, 'VIVE_LIBRARY_ROOT': str(CORE.parent)})
    print('Bounded fields, fragmented unary completion, EOF and transactional cursor refusal passed.')


if __name__ == '__main__':
    main()
