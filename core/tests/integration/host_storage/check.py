"""Exercise ownership and refusal across consecutive native host calls."""
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
EXPORT = CORE / ".lake/build/bin/nativeC"
RUNTIME = CORE / "runtime"


def main():
    with tempfile.TemporaryDirectory() as name:
        out = Path(name)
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

