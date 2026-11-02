"""Compare the admitted and refused outputs, cursors and MXCSR of FMA3 shared libraries."""
import argparse
import ctypes as C
import json
from pathlib import Path
import random
import subprocess
import tempfile

U64 = C.c_uint64


def provider(path):
    run = C.CDLL(str(path.resolve())).vive_swr_float_fma3
    run.argtypes = [C.c_void_p, C.c_size_t] * 3 + [U64] * 13 + [C.POINTER(U64)] * 3
    run.restype = C.c_bool
    return run


def fixture(rng, trial):
    count = rng.choice([0, 1, 7, 8, 9, 31, 48, 128])
    taps = rng.choice([1, 7, 8, 15, 16, 31, 32, 40, 64])
    stride = (taps + 7) // 8 * 8
    phases = rng.choice([1, 2, 3, 8])
    phase = rng.randrange(phases)
    den = rng.choice([2, 31, 113])
    frac = rng.randrange(den)
    step = rng.randrange(phases * 2 + 1)
    rem = rng.randrange(den) if trial % 4 else 0
    edges = [0, 1, 0x7fffff, 0x800000, 0x80000000, 0x7f7fffff, 0xff7fffff, 0x3f800000, 0xbf800000]

    def word(lane):
        match trial % 7:
            case 0: return rng.getrandbits(1) << 31 | rng.randint(112, 139) << 23 | rng.getrandbits(23)
            case 1: return rng.getrandbits(1) << 31 | rng.randint(1, 254) << 23 | rng.getrandbits(23)
            case 2: return rng.choice(edges)
            case 3: return rng.getrandbits(1) << 31 | rng.getrandbits(23)
            case 4: return rng.choice(edges + [0x7f800000, 0xff800000, 0x7f800001, 0xffc00001])
            case 5: return 0x7f7fffff if lane % 2 == 0 else 0xff7fffff
            case _: return rng.choice([0, 0x80000000, 0x3f800000, 0xbf800000])

    def view(n):
        return (C.c_uint32 * n)(*[word(i) for i in range(n)])

    source = view(count * 3 + stride + 8)
    bank = view((phases + 1) * stride)
    ns = rng.randrange(C.sizeof(source)) if trial % 13 == 0 else C.sizeof(source)
    nb = rng.randrange(C.sizeof(bank)) if trial % 17 == 0 else C.sizeof(bank)
    nd = count * 4 - int(count > 0 and trial % 19 == 0)
    return [source, ns, bank, nb], nd, [count, taps, stride, phases, phase, frac, den, step, rem, 0, 0, 4, 5]


def compare(original, candidates, mxcsr):
    rng = random.Random(861732)
    control = mxcsr.getcsr()
    admitted = 0
    for trial in range(2400):
        inputs, nd, scalars = fixture(rng, trial)
        count = scalars[0]
        rounding = (trial % 4) << 13 if trial % 9 == 0 else 0
        observations = []
        for run in [original, *candidates]:
            output = (C.c_uint8 * (count * 4 + 16))(*([0xa5] * (count * 4 + 16)))
            cursors = [U64(0xdeaddead) for _ in range(3)]
            mxcsr.setcsr((control & ~0x603f) | (trial % 64) | rounding)
            ok = run(*inputs, output, nd, *scalars, *[C.byref(v) for v in cursors])
            status = mxcsr.getcsr()
            observations.append((ok, bytes(output), *(v.value for v in cursors), status))
        if any(record != observations[0] for record in observations[1:]):
            raise ValueError(f'FIR differential mismatch on trial {trial}, inputs {scalars}')
        admitted += observations[0][0]
    mxcsr.setcsr(control)
    return {'cases': 2400, 'admitted': admitted, 'refused': 2400 - admitted}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('original', type=Path)
    parser.add_argument('candidates', type=Path, nargs='+')
    parser.add_argument('--cc', default='clang')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        mxcsr_lib = Path(temp) / 'mxcsr.so'
        accessor = '#include <xmmintrin.h>\nunsigned getcsr(void){return _mm_getcsr();}\nvoid setcsr(unsigned x){_mm_setcsr(x);}\n'
        subprocess.run([args.cc, '-shared', '-fPIC', '-O2', '-x', 'c', '-', '-o', mxcsr_lib], input=accessor, text=True, check=True)
        mxcsr = C.CDLL(str(mxcsr_lib))
        mxcsr.getcsr.restype = C.c_uint32
        mxcsr.setcsr.argtypes = [C.c_uint32]
        print(json.dumps(compare(provider(args.original), [provider(p) for p in args.candidates], mxcsr)))
