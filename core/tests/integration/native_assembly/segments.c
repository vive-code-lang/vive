/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "vive_first_word.h"
#include "vive_last_stop.h"
#include <assert.h>

int main(void) {
    uint64_t out;
    const uint8_t raw[] = {0xff, 0x80, 0, 0xab};
    vv_bytes entries[] = {{raw,4}, {NULL,0}, {raw,4}, {raw,3}};
    for (unsigned i = 0; i <= 4; ++i) {
        out = 17;
        bool ok = vive_first_word(entries, 4, i, &out);
        assert(ok == (i == 0 || i == 2));
        assert(out == (ok ? 0xab0080ffu : 17u));
    }
    /* The whole loan must be valid and disjoint from the result. */
    entries[1] = (vv_bytes){(const uint8_t *)&out, sizeof out};
    assert(!vive_first_word(entries, 4, 0, &out));
    entries[1].data = NULL;
    assert(!vive_first_word(entries, 4, 0, &out));
    assert(!vive_first_word(NULL, 0, 0, &out));

    const vv_obj_Span spans[] = {{2,17}, {31,UINT64_MAX}};
    assert(vive_last_stop(spans, 1, &out) && out == 17);
    assert(vive_last_stop(spans, 2, &out) && out == UINT64_MAX);
    assert(!vive_last_stop(NULL, 0, &out) && out == UINT64_MAX);
}
