import math
import random
import struct
from pathlib import Path


def double_bits(value):
    return int.from_bytes(struct.pack('>d', value), 'big')


def candidates():
    for exponent in range(2048):
        for fraction in (0, 1, 2, 3, (1 << 51) - 1, 1 << 51, (1 << 52) - 2, (1 << 52) - 1):
            yield (exponent << 52) + fraction
    for half in range(32768):
        yield double_bits(struct.unpack('>e', half.to_bytes(2, 'big'))[0])
    for power in range(-324, 309):
        base = double_bits(float(f'1e{power}'))
        for offset in range(-3, 4):
            if base + offset >= 0:
                yield base + offset
    rng = random.Random(0xDEC64)
    for _ in range(48000):
        yield rng.getrandbits(63)


out = Path(__file__).with_name('inputs.txt')
magnitudes = set(candidates())
with out.open('w') as f:
    for bits in sorted(magnitudes):
        for mask in (0, 1 << 63):
            print(f'{bits | mask:016x}', file=f)
print('input patterns', 2 * len(magnitudes))
