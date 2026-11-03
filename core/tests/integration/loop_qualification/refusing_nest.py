"""Check which disjoint stores a two-dimensional loop commits before refusing."""
import os
from pathlib import Path
import runpy
import tempfile


HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
check = runpy.run_path(str(HERE.parent / "fixed_byte_reads.py"))["check"]


def cases():
    for mask in range(16):
        first_refusal = next((i for i in range(4) if mask & (1 << i)), 4)
        for capacity in range(6):
            original = bytes(range(160, 160 + capacity))
            written = min(capacity, first_refusal)
            expected = bytes(range(17, 17 + written)) + original[written:]
            result = 4 if written == 4 else None
            yield "row_major", original, mask, 17, result, expected


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="vive-refusing-nest-") as tmp:
        check(CORE, os.environ.get("CC", "cc"), Path(tmp), HERE / "refusing_nest.vive", list(cases()))
