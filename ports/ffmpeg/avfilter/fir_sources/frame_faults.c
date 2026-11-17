/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include <string.h>
#include "fir_sources.h"

static char trace[8], fault;
static unsigned at;
static uint64_t samples, stamp, next_pts;

static bool event(char code)
{
    trace[at++] = code;
    return fault != code;
}
bool ff_vive_fir_fir_coeff_eof(uint64_t h, uint64_t pts) { stamp = pts; return event('E'); }
bool ff_vive_fir_fir_coeff_get(uint64_t h, uint64_t count, uint64_t *raw)
{
    samples = count; *raw = 7; return event('A');
}
bool ff_vive_fir_fir_coeff_fill(uint64_t h, uint64_t raw, uint64_t pts)
{
    assert(raw == 7); stamp = pts; return event('G');
}
bool ff_vive_fir_fir_coeff_free(uint64_t raw) { assert(raw == 7); return event('F'); }
bool ff_vive_fir_fir_coeff_send(uint64_t h, uint64_t raw, uint64_t pts, uint64_t next, uint64_t *status)
{
    assert(raw == 7 && stamp == pts); next_pts = next; *status = (uint64_t)-41;
    return event('D');
}
static void run(uint64_t pts, bool wanted, char fail_at, int result, const char *events)
{
    uint64_t status;
    at = 0; fault = fail_at; memset(trace, 0, sizeof(trace));
    assert(vive_fir_coeff_activate(0, pts, 19, 7, wanted, (uint64_t)-1, (uint64_t)-12,
                                   (uint64_t)-22, &status));
    assert((int64_t)status == result && !strcmp(trace, events));
}
int main(void)
{
    run(19, false, 0, -1, "");
    run(19, true, 0, 0, "E");
    assert(stamp == 19);
    run(15, true, 'A', -12, "A");
    run(15, true, 'G', -22, "AGF");
    run(15, true, 0, -41, "AGD");
    assert(stamp == 15 && samples == 4 && next_pts == 19);
}
