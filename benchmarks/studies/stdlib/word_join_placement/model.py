"""The original nested word rows, separators and observable result digest."""
from functools import cache

MASK = (1 << 64) - 1
PINS = {
    "previous": "590a8fd100da1a765465e0d0c1d4a0749fdab672",
    "initial": "64e489ec1c257df2f2e1e2a8c03e31c165387fcb",
    "initial_issuer": "6ad9f1128441400f94db2fdfaf4c72aa1c965063",
    "dedicated": "290f9dade0b851b9747bf5333d5a03e33c66dae5",
    "dedicated_issuer": "ef33255f5f5941f3a29cd465ca0864b5c772f6ed",
}
LAYOUTS = ("clock-first", "clock-padded")
SHAPES = {
    "no-rows": ((0, 0, 1), (0, 0, 1)),
    "empty-rows": ((64, 0, 1), (4096, 0, 1)),
    "one-row": ((1, 1024, 4), (1, 65536, 4)),
    "large-rows": ((4, 256, 1), (16, 4096, 1)),
    "medium-rows": ((32, 32, 4), (256, 256, 4)),
    "short-rows": ((128, 8, 1), (4096, 16, 1)),
    "no-separator": ((32, 32, 0), (256, 256, 0)),
}


@cache
def digest(shape):
    rows, width, gap = shape
    values = []
    for i in range(rows):
        if i:
            values.extend(range(rows * width + 1, rows * width + gap + 1))
        values.extend(range(i * width + 1, (i + 1) * width + 1))
    answer = len(values)
    for value in reversed(values):
        answer = ((answer * 33) ^ value) & MASK
    return answer
