/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include <string.h>
#include "vive_pan.h"

static char trace[16], reject;
static unsigned n;
static bool record(char code) { trace[n++] = code; return code != reject; }
bool vpan_output(uint64_t link, uint64_t input, uint64_t *out)
{
    *out = 2;
    return record('O');
}
bool vpan_convert(uint64_t link, uint64_t src, uint64_t dst) { return record('C'); }
bool vpan_properties(uint64_t src, uint64_t dst)             { return record('P'); }
bool vpan_free_frame(uint64_t frame)                         { return record(frame == 1 ? 'i' : 'o'); }
bool vpan_copy_layout(uint64_t link, uint64_t dst, uint64_t *code)
{
    *code = record('L') ? 0 : (uint64_t)-7;
    return true;
}
bool vpan_send(uint64_t link, uint64_t frame, uint64_t *code)
{
    assert(frame == 2);
    *code = (uint64_t)-23;
    return record('S');
}

static void check(char fail, const char *events, int result)
{
    uint64_t value;
    n = 0;
    reject = fail;
    memset(trace, 0, sizeof(trace));
    assert(vive_pan_frame(0, 1, (uint64_t)-12, &value));
    assert((int64_t)value == result && !strcmp(trace, events));
}

int main(void)
{
    check(0, "OCPLiS", -23);
    check('O', "Oi", -12);
    check('L', "OCPLoi", -7);
}
