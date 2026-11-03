"""Exercise zero-default observations, complete writes, and allocator refusal through native exports."""
from pathlib import Path
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
ISSUER = CORE / ".lake/build/bin/nativeC"
CC = os.environ.get("CC", "clang")

HOOKS = """#include <stdlib.h>
#include <string.h>
extern int refuse, zeros, overwrites;
static inline void *zero(size_t n, size_t w) {
    ++zeros;
    return refuse ? NULL : calloc(n,w);
}
static inline void *overwrite(size_t n, size_t w) {
    ++overwrites;
    void *p = refuse ? NULL : malloc(n*w);
    if (p) memset(p, 0xa5, n*w);
    return p;
}
#define VV_CALLOC zero
#ifdef ALLOW_OVERWRITE
#define VV_OVERWRITE_ALLOC overwrite
#endif
"""
DRIVER = """#include <stdbool.h>
#include <stdint.h>
#include <assert.h>
int zeros, overwrites, refuse;
bool vive_filled(uint64_t, uint64_t *);
bool vive_partial(uint64_t, uint64_t *);
int main(void) {
    for (uint64_t mode = 0; mode <= 1; ++mode) {
        uint64_t n = 99;
        assert(vive_filled(mode,&n) && n == 42);
        assert(vive_partial(mode,&n) && n == (mode ? 31 : 0));
    }
    refuse=1;
    uint64_t n=99;
    assert(!vive_filled(0,&n) && n==99);
    assert(!vive_partial(0,&n) && n==99);
#ifdef ALLOW_OVERWRITE
    assert(zeros==3 && overwrites==3);
#else
    assert(zeros==6 && overwrites==0);
#endif
}
"""

with tempfile.TemporaryDirectory() as temp:
    work = Path(temp)
    (work / "hooks.h").write_text(HOOKS)
    (work / "driver.c").write_text(DRIVER)
    for name in ("filled", "partial"):
        with (work / f"{name}.c").open("w") as output:
            subprocess.run([ISSUER, "export", HERE / "owners.vive", name, f"vive_{name}"],
                           stdout=output, check=True)
    for flags in ([], ["-DALLOW_OVERWRITE"]):
        subprocess.run([CC, "-O2", "-I", CORE / "runtime", "-include", work / "hooks.h", *flags,
                        work / "filled.c", work / "partial.c", work / "driver.c", "-o", work / "run"],
                       check=True)
        subprocess.run([work / "run"], check=True)
print("Both allocator policies preserved all initialization and refusal observations.")
