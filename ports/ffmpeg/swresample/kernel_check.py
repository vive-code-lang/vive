"""Compare the checked FIR to a scalar model with a closed-form rational clock."""
import argparse
import ctypes as C
from pathlib import Path
from random import Random
import struct
import subprocess

HERE = Path(__file__).resolve().parent


def signed(x, bits):
    return ((x + (1 << (bits - 1))) % (1 << bits)) - (1 << (bits - 1))


def model(src, bank, taps, stride, phases, phase, frac, den, step, rem, linear, count):
    origin, advance = phase * den + frac, step * den + rem
    dest = []
    for t in range(count):
        absolute, f = divmod(origin + advance * t, den)
        s, p = divmod(absolute, phases)
        def sums(row):
            products = [src[s+i] * bank[row*stride+i] for i in range(taps)]
            return signed(16384 + sum(products[::2]), 32) + signed(sum(products[1::2]), 32)
        value = sums(p)
        if linear:
            slope = signed(sums(p + 1) - value, 32) * f
            value = signed(value + (abs(slope) // den) * (1 if slope >= 0 else -1), 32)
        dest.append(max(-32768, min(32767, value >> 15)))
    absolute, f = divmod(origin + count * advance, den)
    used, next_phase = divmod(absolute, phases)
    return dest, (used, next_phase, f)


def kernel(build, runtime, native, cc):
    build.mkdir(parents=True, exist_ok=True)
    source = build / 'fir.c'
    with source.open('w') as stream:
        subprocess.run([native, 'export', HERE/'fir.vive', 'swr_fir_s16', 'vive_swr_fir_s16'], stdout=stream, check=True)
    library = build/'fir-test.so'
    subprocess.run([cc, '-shared', '-fPIC', '-O2', '-I', runtime, source, '-o', library], check=True)
    func = C.CDLL(str(library)).vive_swr_fir_s16
    func.restype = C.c_bool
    func.argtypes = [C.c_void_p, C.c_size_t] * 3 + [C.c_uint64] * 11 + [C.POINTER(C.c_uint64)] * 3
    rng = Random(189621)
    total = 512
    samples = 0
    for case in range(total):
        count, taps, phases, den = rng.randint(1, 24), rng.randint(1, 18), rng.choice([1, 2, 3, 7, 19]), rng.randint(1, 100000)
        stride = (taps + 7) & -8
        phase, frac, step, rem = rng.randrange(phases * 3), rng.randrange(den), rng.randrange(3*phases+1), rng.randrange(den)
        linear, big = (case >> 1) & 1, case & 1
        end = (phase*den+frac+count*(step*den+rem)) // (den*phases)
        data = [rng.choice([-32768, 32767, rng.randrange(-32768,32768)]) for _ in range(end+taps+1)]
        weights = [rng.choice([-32768, 32767, rng.randrange(-32768,32768)]) for _ in range((phases+1)*stride)]
        expected, state = model(data, weights, taps, stride, phases, phase, frac, den, step, rem, linear, count)
        endian = '>' if big else '<'
        src = struct.pack(endian + str(len(data)) + 'h', *data)
        bank = struct.pack(endian + str(len(weights)) + 'h', *weights)
        dst = C.create_string_buffer(2*count)
        outputs = [C.c_uint64() for _ in range(3)]
        ok = func(src, len(src), bank, len(bank), dst, len(dst), count, taps, stride, phases,
                  phase, frac, den, step, rem, linear, big, *(C.byref(v) for v in outputs))
        assert ok and tuple(v.value for v in outputs) == state, (case, state)
        assert struct.unpack(endian + str(count) + 'h', dst.raw) == tuple(expected), case
        samples += count
    binary = build/'safety'
    subprocess.run([cc, '-std=c11', '-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all',
                    '-I', HERE, '-I', build, '-I', runtime, HERE/'safety.c', '-o', binary], check=True)
    subprocess.run([binary], check=True)
    return {'seed':189621,'kernel_cases':total,'kernel_samples':samples,'byte_orders':['little','big']}


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--out', type=Path, required=True); cli.add_argument('--runtime', type=Path, required=True)
    cli.add_argument('--native', type=Path, required=True); cli.add_argument('--cc', default='cc')
    a = cli.parse_args()
    print(kernel(a.out.resolve(), a.runtime.resolve(), a.native.resolve(), a.cc))
