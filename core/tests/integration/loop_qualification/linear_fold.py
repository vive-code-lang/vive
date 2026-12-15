"""Compare linear byte folds and scalar near misses with bit-at-a-time updates."""
import os
from pathlib import Path
import sys
import tempfile

CORE = Path(__file__).resolve().parents[3]
SOURCE = Path(__file__).with_suffix(".vive")
sys.path.insert(0, str(CORE.parent))
from core.tests.integration.loop_report import selected
from core.tests.integration.reference_cases import Frame, check_native, load_frame_image

MASK = (1 << 64) - 1
POLYNOMIALS = {"castagnoli": 0x82f63b78, "feedback16": 0xa6bc}
FOLDED = ("ieee_bits", "packed", *POLYNOMIALS, "wide", "typed")
SCALAR = ("short", "live", "refusal", "nonlinear")


def expected(name, data, seed):
    if name == "typed" and len(data) > 32:
        return None
    polynomial = POLYNOMIALS.get(name, 0xedb88320)
    state = seed if name == "wide" else seed & 0xffffffff
    bit = 0
    for byte in data:
        if name == "refusal" and byte == 54:
            return None
        state ^= byte
        for _ in range(7 if name == "short" else 8):
            bit = state & 1
            state >>= 1
            if bit:
                state = (state + polynomial) & MASK if name == "nonlinear" else state ^ polynomial
    return bit if name == "live" else state


def cases():
    tape = bytes((i * 79 + 7) % 256 for i in range(83))
    for name in (*FOLDED, *SCALAR):
        offers = selected(CORE / ".lake/build/bin", SOURCE, name)
        folded = any(o["kind"] == "linearFold" for o in offers)
        assert folded == (name in FOLDED), (name, offers)
        for n in (0, 1, 15, 16, 17, 31, 32, len(tape)):
            data = tape[:n]
            for seed in (0, 0x12345678, 0xffffffff, MASK):
                word = expected(name, data, seed)
                yield Frame(name, (), data, (seed,), word is not None, data, word)


if __name__ == "__main__":
    frames = list(cases())
    with tempfile.TemporaryDirectory() as tmp:
        image = load_frame_image(CORE, os.getenv("CC", "clang"), Path(tmp), SOURCE, frames, "vive_", ["-O3"])
        check_native(image, "vive_", frames, sentinel=91)
    print(f"{len(frames)} folded and scalar updates matched the bit recurrence.")
