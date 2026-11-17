/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>

static __attribute__((noinline)) double before(double x, double y, double z) { return x*y+z; }
#include "checked.h"
static __attribute__((noinline)) double after(double x, double y, double z) { return x*y+z; }

int main(void) {
    /* Single rounding produces -2^-104 and two roundings produce zero. */
    volatile double x = 1.0 + 0x1p-52, y = 1.0 - 0x1p-52, z = -1.0;
    assert(before(x,y,z) == after(x,y,z));
    uint64_t zero = 1;
    assert(vive_policy(0,0,0,&zero));
}
