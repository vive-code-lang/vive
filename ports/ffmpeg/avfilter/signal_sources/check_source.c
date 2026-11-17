/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include <string.h>
#include "signal_sources.h"

static char trace[12], fail_at;
static size_t at;
static uint64_t samples, stamp, next_pts;

static bool event(char code)
{
    trace[at++] = code;
    return fail_at != code;
}

static bool offer(char kind, uint64_t *status)
{
    *status = event(kind) ? 0 : (uint64_t)-12;
    return true;
}
bool vss_sample_format(uint64_t host, uint64_t fmt, uint64_t *status)
{
    return offer(fmt == 0 ? 'S' : 'B', status);
}
bool vss_sample_rate(uint64_t host, uint64_t *status) { return offer('R', status); }
bool vss_layout(uint64_t host, uint64_t mono, uint64_t *status)
{
    return offer(mono ? 'M' : 'L', status);
}

bool vss_invalid_request(uint64_t host, uint64_t value) { return event('W'); }
bool vss_eof(uint64_t host, uint64_t pts)              { stamp = pts; return event('E'); }
bool vss_allocate(uint64_t host, uint64_t n, uint64_t *raw)
{
    samples = n; *raw = 7;
    return event('A');
}
bool vss_generate(uint64_t host, uint64_t raw)         { assert(raw == 7); return event('G'); }
bool vss_free(uint64_t raw)                            { assert(raw == 7); return event('F'); }
bool vss_deliver(uint64_t host, uint64_t raw, uint64_t pts, uint64_t next, uint64_t *result)
{
    assert(raw == 7);
    stamp = pts; next_pts = next; *result = (uint64_t)-41;
    return event('D');
}

static void activate(uint64_t pts, uint64_t count, bool wanted, bool early,
                     char fault, const char *events, int result)
{
    uint64_t status;
    at = 0; memset(trace, 0, sizeof(trace)); fail_at = fault;
    assert(vive_source_activate(0, pts, 90, count, wanted, early ? 0 : 1,
                                (uint64_t)-1, (uint64_t)-12, (uint64_t)-22, &status));
    assert((int64_t)status == result && !strcmp(trace, events));
}

static void negotiate(uint64_t kind, char failure, const char *expected)
{
    uint64_t status;
    at = 0; memset(trace, 0, sizeof(trace)); fail_at = failure;
    assert(vive_source_formats(0, kind, &status));
    assert((int64_t)status == (failure ? -12 : 0) && !strcmp(trace, expected));
}

int main(void)
{
    negotiate(0, 0, "RL");
    negotiate(1, 'M', "SM");
    negotiate(2, 0, "BMR");
    activate(90, 16, 0, 0, 0, "", -1);
    activate(90, 16, 0, 1, 0, "E", 0);
    assert(stamp == 90);
    activate(90, 16, 1, 0, 0, "E", 0);
    activate(80, 16, 1, 0, 0, "AGD", -41);
    assert(samples == 10 && stamp == 80 && next_pts == 90);
    activate(5, 0, 1, 0, 0, "WAGD", -41);
    assert(samples == 85 && stamp == 5 && next_pts == 90);
    activate(5, 10, 1, 0, 'A', "A", -12);
    activate(5, 10, 1, 0, 'G', "AGF", -22);
}
