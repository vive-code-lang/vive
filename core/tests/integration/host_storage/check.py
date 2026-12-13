"""Exercise ownership and refusal across consecutive native host calls."""
import ctypes as c
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
EXPORT = CORE / ".lake/build/bin/nativeC"
RUNTIME = CORE / "runtime"


def check_wide_call(work):
    """Check all write extents, including results, against each borrowed row."""
    class Span(c.Structure):
        _fields_ = [("data", c.c_void_p), ("len", c.c_size_t)]

    count = 40
    places = " ".join(f"w{i}" for i in range(count))
    source = work / "wide.vive"
    source.write_text(f"""pub fn copy_first(edit {places}:mutbytes, rows:slice<bytes>) -> n:word
  row := rows[0]
  w0[0] = row[0]
  n = rows.len
""")
    unit, lib = work / "wide.c", work / "wide.so"
    with unit.open("wb") as stream:
        subprocess.run([EXPORT, "export", source, "copy_first", "vive_copy_first"], stdout=stream, check=True)
    subprocess.run([os.environ.get("CC", "clang"), "-O2", "-shared", "-fPIC", "-I", RUNTIME, unit, "-o", lib], check=True)
    call = c.CDLL(str(lib)).vive_copy_first
    call.argtypes = [c.c_void_p, c.c_size_t] * count + [c.POINTER(Span), c.c_size_t, c.POINTER(c.c_uint64)]
    call.restype = c.c_bool
    data = (c.c_uint8 * (2 * count + 1))()
    base = c.addressof(data)
    writers = [(base + 2 * ((7 * i) % count), 2) for i in range(count)]
    writers[2] = writers[3] = (base, 0)
    data[-1] = 17
    reader = Span(base + 2 * count, 1)
    rows = (Span * 3)(reader, reader, Span(None, 0))
    n = c.c_uint64()
    def run():
        return call(*(x for span in writers for x in span), rows, len(rows), c.byref(n))
    assert run() and (data[0], n.value) == (17, 3)
    data[-1] = 25
    for conflict in (Span(writers[-1][0] + 1, 1), Span(c.addressof(n), 1), Span(None, 1)):
        rows[2] = conflict
        assert not run() and data[0] == 17
    rows[2] = reader
    writers[2] = (base + 1, 1)
    assert not run() and data[0] == 17


def main():
    with tempfile.TemporaryDirectory() as name:
        out = Path(name)
        check_wide_call(out)
        subprocess.run([EXPORT, "export-many", HERE / "state.vive", out,
                        "remember", "vive_remember", "increment", "vive_increment",
                        "--workspace-root", "vive_increment"], check=True)
        allocator = out / "allocator.h"
        allocator.write_text("#include <stddef.h>\nvoid *snapshot_malloc(size_t);\n#define VV_MALLOC snapshot_malloc\n")
        subprocess.run([os.environ.get("CC", "clang"), "-std=c11", "-O2", "-pthread", "-I", out,
                        "-I", RUNTIME, "-include", allocator, out / "vive_increment.c", out / "vive_remember.c",
                        HERE / "host.c", RUNTIME / "runtime.c", "-o", out / "test"], check=True)
        subprocess.run([out / "test"], check=True)
        rejected = subprocess.run([EXPORT, "export", CORE / "bench/native/export-buffer.vive", "bump_first",
                                   "vive_test_grow", "--workspace-root", "vive_test_grow"], capture_output=True, text=True)
        assert rejected.returncode and "stable owner header" in rejected.stderr


if __name__ == "__main__":
    main()

