"""A live realloc must replace its predecessor in the glibc high-water mark."""
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile
import unittest

SOURCE = Path(__file__).resolve().parents[3] / "core/bench/owned-vector"
PROGRAM = """
#include "alloc_audit.h"
#include <assert.h>
#include <stdint.h>
#include <stdlib.h>

#ifdef OWNED_AUDIT_HEAP
static void check(size_t blocks, size_t requested, size_t peak) {
    struct allocation_heap s = allocation_audit_heap();
    assert(s.live_blocks == blocks && s.live_requested_bytes == requested);
    assert(s.live_usable_bytes >= requested && s.peak_requested_bytes == peak);
}
#else
#define check(blocks, requested, peak) ((void)0)
#endif

int main(void) {
    allocation_audit_begin();
    void *a = malloc(11), *b = calloc(2, 7);
    check(2, 25, 25);
    a = realloc(a, 31);
    check(2, 45, 45);
    assert(realloc(a, SIZE_MAX) == NULL);
    check(2, 45, 45);
    free(b);
    a = realloc(a, 5);
    check(1, 5, 45);
    assert(realloc(a, 0) == NULL);
    check(0, 0, 45);
    allocation_audit_end();
}
"""


@unittest.skipUnless(platform.libc_ver()[0] == "glibc" and shutil.which("clang"),
                     "requires Linux glibc and Clang")
class HeapObserverTest(unittest.TestCase):
    def test_live_resize_and_historical_counts(self):
        with tempfile.TemporaryDirectory() as tmp:
            dest = Path(tmp)
            client = dest / "resize.c"
            client.write_text(PROGRAM)
            vector_audit = SOURCE / "alloc_audit.c"
            set_audit = SOURCE.parent / "owned-collections/set_heap.c"
            for audit, flags, expected in (
                (vector_audit, [], [1, 1, 0, 2, 2, 0]),
                (vector_audit, ["-DOWNED_AUDIT_HEAP"], [1, 1, 0, 2, 2, 0, 61, 45, 0, 0]),
                (set_audit, [], [2, 2, 2, 45, 61] + [0] * 8),
            ):
                with self.subTest(audit=audit, flags=flags):
                    exe = dest / "resize"
                    subprocess.run(["clang", "-std=c11", "-O2", "-fno-builtin", *flags, "-I", SOURCE,
                                    audit, client, "-o", exe], check=True)
                    run = subprocess.run([exe], capture_output=True, text=True, check=True)
                    self.assertEqual(list(map(int, run.stderr.split())), expected)
