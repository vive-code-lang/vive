/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include "ieee.h"

extern void vv_test_arm_x87(void), vv_test_clear_x87(void);
extern unsigned vv_test_x87_state(void);
extern bool vive_after_callback(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
extern bool vive_import_after_write(uint8_t *, size_t, uint64_t, uint64_t *);
static unsigned callbacks;

bool vv_test_environment(uint64_t mode) {
    ++callbacks;
    vv_test_arm_x87();
    return mode != 0;
}

int main(void) {
    uint8_t bytes[2] = {3, 5};
    uint64_t out = 123;
    unsigned mxcsr = _mm_getcsr() | 0x24u; /* sticky divide-by-zero and inexact */
    _mm_setcsr(mxcsr);
    vv_ieee_control admitted = vv_ieee_save();
    vv_test_arm_x87();
    unsigned pending = vv_test_x87_state();
    assert((pending & 0x81) == 0x81 && ((pending >> 16) & 1) == 0);
    assert(!vive_after_callback(bytes, 2, 1, 7, &out));
    assert(out == 123 && bytes[0] == 3 && bytes[1] == 5 && !callbacks);
    assert(vive_import_after_write(bytes, 2, UINT32_C(0xff800001), &out));
    assert(out == UINT32_C(0xff800001) && bytes[0] == 42 && bytes[1] == 5);
    /* Reenter with admitted controls, then return to the pending caller. */
    vv_ieee_control foreign = vv_ieee_save();
    vv_ieee_restore(admitted);
    assert(vv_ieee_admitted());
    vv_ieee_restore(foreign);
    vv_ieee_restore(foreign);
    unsigned after = vv_test_x87_state();
    assert((after >> 16) == (pending >> 16));
    assert((after & 0xbfu) == (pending & 0xbfu)); /* exception flags and summary */
    assert(_mm_getcsr() == mxcsr);
    vv_test_clear_x87();

    for (unsigned mode = 0; mode < 2; ++mode) {
        assert(vive_after_callback(bytes, 2, mode, UINT64_C(9007199254740993), &out));
        unsigned restored = vv_test_x87_state();
        assert(((restored >> 16) & 0x0c3f) == 0x003f && (restored & 1));
        assert(callbacks == mode + 1 && bytes[1] == (mode ? 1 : 2));
        assert(out == UINT64_C(0x4340000000000000));
    }
    vv_test_clear_x87();
    puts("Pending x87 entry preserved controls and exception flags. Both foreign exits restored masked controls.");
}
