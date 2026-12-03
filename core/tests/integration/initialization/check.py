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
bool vive_gap(uint64_t, uint64_t *);
bool vive_mostly_zero(uint64_t, uint64_t *);
bool vive_large(uint64_t *);
int main(void) {
    for (uint64_t mode = 0; mode <= 1; ++mode) {
        uint64_t n = 99;
        assert(vive_filled(mode,&n) && n == 42);
        assert(vive_partial(mode,&n) && n == (mode ? 31 : 0));
    }
    const uint64_t expected[6]={5,0,0,8,9,10};
    for (uint64_t i=0;i<6;++i) {
        uint64_t n=99;
        assert(vive_gap(i,&n) && n==expected[i]);
        assert(vive_mostly_zero(i,&n) && n==(i==5 ? 10 : 0));
    }
    uint64_t n=99;
    assert(!vive_large(&n) && n==99);
    refuse=1;
    assert(!vive_filled(0,&n) && n==99);
    assert(!vive_partial(0,&n) && n==99);
#ifdef ALLOW_OVERWRITE
    assert(zeros==6 && overwrites==12);
#else
    assert(zeros==18 && overwrites==0);
#endif
}
"""

with tempfile.TemporaryDirectory() as temp:
    work = Path(temp)
    (work / "hooks.h").write_text(HOOKS)
    (work / "driver.c").write_text(DRIVER)
    sources = []
    for name in ("filled", "partial", "gap", "mostly_zero", "large"):
        source = work / f"{name}.c"
        with source.open("w") as output:
            subprocess.run([ISSUER, "export", HERE / "owners.vive", name, f"vive_{name}"],
                           stdout=output, check=True)
        sources.append(source)
    for flags in ([], ["-DALLOW_OVERWRITE"]):
        subprocess.run([CC, "-O2", "-Werror", "-I", CORE / "runtime", "-include", work / "hooks.h", *flags,
                        *sources, work / "driver.c", "-o", work / "run"],
                       check=True)
        subprocess.run([work / "run"], check=True)
print("Both allocator policies preserved all initialization and refusal observations.")
