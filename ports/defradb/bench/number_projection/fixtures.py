"""Typed JSON number inputs for the independent Rust oracle."""

import random


def cases():
    rng = random.Random(20261026)
    mask = (1 << 64) - 1
    signed = [-1, -(1 << 63), (1 << 63) - 1, 0, 1]
    unsigned = [0, 1, mask, (1 << 63) - 1, 1 << 63]
    for power in range(52, 64):
        # Both parity choices at the halfway point between neighboring binary64s.
        spacing = 1 << max(0, power - 52)
        for offset in (-1, 0, 1, spacing // 2 - 1, spacing // 2, spacing // 2 + 1,
                       spacing + spacing // 2 - 1, spacing + spacing // 2, spacing + spacing // 2 + 1):
            value = (1 << power) + offset
            unsigned.append(value)
            if value < 1 << 63:
                signed.extend((-value, value))
    signed += [rng.randrange(-(1 << 63), 1 << 63) for _ in range(1024)]
    unsigned += [rng.getrandbits(64) for _ in range(1024)]
    floats = [0, 1, 0x000fffffffffffff, 0x0010000000000000, 0x3fefffffffffffff,
              0x3ff0000000000000, 0x3ff0000000000001, 0x7fefffffffffffff]
    floats += [x | (1 << 63) for x in floats]
    floats += [x for x in (rng.getrandbits(64) for _ in range(1024)) if x >> 52 & 0x7ff != 0x7ff]
    return dict.fromkeys((kind, value & mask) for kind, values in (("i", signed), ("u", unsigned), ("f", floats)) for value in values)


if __name__ == "__main__":
    for kind, value in cases():
        print(kind, value)
