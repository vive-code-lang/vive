/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

/* Match the actual Source entry; this is test transport, not its public ABI. */
#if VIVE_R2_INPUT_WORDS == 1
extern bool vive_r2_entry(uint64_t, uint64_t *, uint64_t *);
#elif VIVE_R2_INPUT_WORDS == 2
extern bool vive_r2_entry(uint64_t, uint64_t, uint64_t *, uint64_t *);
#elif VIVE_R2_INPUT_WORDS == 3
extern bool vive_r2_entry(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
#else
#error "VIVE_R2_INPUT_WORDS must select one, two or three inputs"
#endif

bool vive_loop(uint64_t a, uint64_t b, uint64_t c,
               uint64_t *first, uint64_t *second, uint64_t *padding) {
#if VIVE_R2_INPUT_WORDS == 1
    if (b || c) abort();
    bool ok = vive_r2_entry(a, first, second);
#elif VIVE_R2_INPUT_WORDS == 2
    if (c) abort();
    bool ok = vive_r2_entry(a, b, first, second);
#else
    bool ok = vive_r2_entry(a, b, c, first, second);
#endif
    /* Forward real result places directly, including incorrect writes on false. */
    if (ok) *padding = 0;
    return ok;
}
