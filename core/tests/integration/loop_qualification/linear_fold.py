"""Check inferred affine byte folds against independent bit-at-a-time semantics."""
import ctypes
from pathlib import Path
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[4]
CORE = ROOT/'core'
SOURCE = ROOT/'benchmarks/studies/surface/crc32/bit_steps.vive'
MASK = (1 << 64) - 1


def run_case(work, name, source, polynomial, *, rounds=8, observe=False, nonlinear=False, refusal=None, seed_mask=0xffffffff):
    src = work/(name+'.vive')
    src.write_text(source)
    out = work/(name+'.c')
    with out.open('w') as stream:
        subprocess.run([CORE/'.lake/build/bin/nativeC', 'export', src, 'update_bits', 'vive_fold'], check=True, stdout=stream)
    picked = 'uint32_t acc' in out.read_text()
    if picked != (rounds == 8 and not observe and not nonlinear and refusal is None):
        raise AssertionError((name, 'unexpected fold selection', picked))
    lib = work/(name+'.so')
    subprocess.run([os.getenv('CC','clang'), '-O3', '-shared', '-fPIC', '-I', CORE/'runtime', out, '-o', lib], check=True)
    u64 = ctypes.c_uint64
    fn = ctypes.CDLL(str(lib)).vive_fold
    fn.argtypes = (ctypes.c_void_p, ctypes.c_size_t, u64, ctypes.POINTER(u64))
    fn.restype = ctypes.c_bool
    tape = bytes((i*79+7) % 256 for i in range(83))
    for n in (0, 1, 15, 16, 17, 31, 32, len(tape)):
        for seed in (0, 0x12345678, 0xffffffff, MASK):
            expected, seen = seed & seed_mask, 0
            for b in tape[:n]:
                expected ^= b
                for _ in range(rounds):
                    seen = expected & 1
                    expected >>= 1
                    if seen:
                        expected = expected + polynomial if nonlinear else expected ^ polynomial
                        expected &= MASK
            if observe: expected = seen
            word = u64(91)
            ok = fn(tape, n, seed, ctypes.byref(word))
            if refusal is not None and refusal in tape[:n]:
                if ok or word.value != 91:
                    raise AssertionError((name, n, 'lost byte-dependent refusal'))
                continue
            if not ok or word.value != expected:
                raise AssertionError((name,n,seed,word.value,expected))
    print(name, 'folded' if picked else 'scalar')


def main():
    with tempfile.TemporaryDirectory(prefix='vive-linear-fold-test-') as tmp:
        work = Path(tmp)
        src = SOURCE.read_text()
        run_case(work, 'packed-octets', src.replace('data:bytes ', 'data:bytes<u8> '), 0xedb88320)
        for polynomial in (0x82f63b78, 0xa6bc):
            candidate = src.replace('0xedb88320', hex(polynomial)).replace('xor seed seed byte', 'xor seed byte seed')
            run_case(work, f'feedback-{polynomial:x}', candidate, polynomial)
        wide = src.replace('and seed seed 0xffffffff','set seed seed')
        run_case(work,'full-word',wide,0xedb88320,seed_mask=MASK)
        run_case(work,'seven-rounds',src.replace('set count 8','set count 7'),0xedb88320,rounds=7)
        live = src.replace('set i 0','set i 0\n  set bit 0').replace('set result seed','set result bit')
        run_case(work,'live-temporary',live,0xedb88320,observe=True)
        refused = src.replace('xor seed seed byte', 'eq byte 54 -> refused mix\nmix:\n  xor seed seed byte')
        refused = refused.replace('done:\n', 'refused: return err\ndone:\n')
        run_case(work,'refusing-byte',refused,0xedb88320,refusal=54)
        run_case(work,'nonlinear',src.replace('xor seed seed 0xedb88320','add seed seed 0xedb88320'),0xedb88320,nonlinear=True)


if __name__ == '__main__':
    main()
