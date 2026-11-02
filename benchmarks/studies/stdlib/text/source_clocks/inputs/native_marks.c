// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <stdbool.h>
#include <stdint.h>

extern void xatu_clock_begin(void);
extern void xatu_clock_end(void);

bool vive_text_mark(uint64_t phase, uint64_t tag) {
    (void)tag;
    if (phase == 1) xatu_clock_begin();
    else xatu_clock_end();
    return true;
}

// These registered callers use the driver's elapsed output.
bool vive_text_elapsed(uint64_t mode, uint64_t *ticks) {
    (void)mode;
    (void)ticks;
    return false;
}
