"""Build the native limit export and exercise its copied-word ABI."""

import argparse
import ctypes
from pathlib import Path
import subprocess
import tempfile


def check(core, work):
    source = Path(__file__).resolve().parents[1] / "limit/native.vive"
    generated = work / "limit.c"
    with generated.open("w") as output:
        subprocess.run([core / ".lake/build/bin/nativeC", "export", source,
                        "limit_export", "vive_limit_action"], stdout=output, check=True)
    library = work / "limit.so"
    runtime = core / "runtime"
    subprocess.run(["clang", "-O2", "-std=c11", "-fPIC", "-shared", "-pthread",
                    f"-I{runtime}", generated, runtime / "runtime.c", "-o", library], check=True)

    word = ctypes.c_uint64
    limit = ctypes.CDLL(str(library)).vive_limit_action
    limit.argtypes = [ctypes.POINTER(word), ctypes.c_size_t, ctypes.POINTER(word)]
    limit.restype = ctypes.c_bool

    def run(values, expected):
        frame = (word * len(values))(*values)
        result = word(3)
        assert limit(frame, len(frame), ctypes.byref(result)) == (expected is not None)
        assert result.value == (3 if expected is None else expected), (values, result.value)
        assert list(frame) == values

    # Each frame holds bounded, limit, offset, rows polled, and rows returned.
    run([1, 0, 10, 0, 0], 0)  # Stop before polling even with an offset.
    run([0, 0, 2, 1, 0], 1)  # Skip the last offset row.
    run([0, 0, 2, 2, 0], 2)  # Emit the first visible row.
    run([1, 2, 0, 2, 2], 0)  # The bounded page is full.
    run([1, 2**64 - 1, 0, 2**63, 2**63], 2)
    for size in range(5):
        run([1, 0, 10, 0, 0][:size], None)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path, help="Vive core directory with a built nativeC")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        check(args.core.resolve(), Path(work))
    print("Native limit actions and short frames passed")
