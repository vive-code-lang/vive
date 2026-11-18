/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include "correlation.h"

typedef struct {
    uint64_t queued[2], pts;
    int pending, fail_put, fail_peek, ack;
    int allocations, releases, writes, drains, published;
    bool end, fail_new, fail_row;
} Queue;

static Queue *q(uint64_t h) { return (Queue *)(uintptr_t)h; }
bool vxc_downstream(uint64_t h, uint64_t *code) { *code = 0; return true; }
bool vxc_stop(uint64_t h, uint64_t i, uint64_t code) { return true; }
bool vxc_geometry(uint64_t h, uint64_t *size, uint64_t *channels, uint64_t *used,
                  uint64_t *end, uint64_t *pts)
{
    *size = 2; *channels = 1; *used = 0; *end = q(h)->end; *pts = q(h)->pts;
    return true;
}
bool vxc_take(uint64_t h, uint64_t i, uint64_t *raw, uint64_t *stamp)
{
    if (!q(h)->pending || i) return false;
    q(h)->pending = 0; *stamp = 101; *raw = h;
    return true;
}
bool vxc_put(uint64_t h, uint64_t i, uint64_t raw, uint64_t *status)
{
    assert(raw == h);
    q(h)->writes++;
    *status = q(h)->fail_put;
    return true;
}
bool vxc_free(uint64_t raw) { q(raw)->releases++; return true; }
bool vxc_set_time(uint64_t h, uint64_t pts) { q(h)->pts = pts; return true; }
bool vxc_buffered(uint64_t h, uint64_t i, uint64_t *n) { *n = q(h)->queued[i]; return true; }
bool vxc_capacity(uint64_t h, uint64_t i, uint64_t *n) { *n = 8; return true; }
bool vxc_resize(uint64_t h, uint64_t i, uint64_t n) { return true; }
bool vxc_peek(uint64_t h, uint64_t i, uint64_t n, uint64_t *code) { *code = i ? q(h)->fail_peek : 0; return true; }
bool vxc_new(uint64_t h, uint64_t n, uint64_t *raw) { q(h)->allocations++; *raw = h; return !q(h)->fail_new; }
bool vxc_row(uint64_t h, uint64_t i, uint64_t raw, uint64_t n, uint64_t used, uint64_t *next)
{
    *next = 1;
    return !q(h)->fail_row;
}
bool vxc_set_used(uint64_t h, uint64_t n) { return true; }
bool vxc_stamp(uint64_t raw, uint64_t pts) { return true; }
bool vxc_drain(uint64_t h, uint64_t i, uint64_t n) { q(h)->drains++; return true; }
bool vxc_send(uint64_t h, uint64_t raw, uint64_t *code) { *code = 0; return true; }
bool vxc_ack(uint64_t h, uint64_t i) { return q(h)->ack && i == 1; }
bool vxc_mark_end(uint64_t h) { q(h)->end = true; return true; }
bool vxc_publish(uint64_t h, uint64_t eof, uint64_t pts) { q(h)->published++; return true; }
bool vxc_ready(uint64_t h, uint64_t priority) { return true; }
bool vxc_wanted(uint64_t h, uint64_t *yes) { *yes = 0; return true; }
bool vxc_request(uint64_t h, uint64_t i) { return true; }

static int64_t activate(Queue *state)
{
    uint64_t code;
    bool ok = vive_correlation_activate((uintptr_t)state, (uint64_t)-9, (uint64_t)-10, (uint64_t)-12, &code);
    return ok ? (int64_t)code : -99;
}

int main(void)
{
    Queue input = {.pending = 1, .pts = UINT64_C(1) << 63, .fail_put = -33};
    assert(activate(&input) == -33 && input.releases == 1 && input.pts == 101);
    Queue peek = {.queued = {6, 8}, .fail_peek = -44};
    assert(activate(&peek) == -44 && peek.allocations == 0 && peek.drains == 0);
    Queue output = {.queued = {6, 8}, .fail_new = true};
    assert(activate(&output) == -12 && output.drains == 0 && output.releases == 0);
    output.fail_new = false;
    output.fail_row = true;
    assert(activate(&output) == -99 && output.drains == 0 && output.releases == 1);
    Queue padding = {.ack = 1, .fail_new = true};
    assert(activate(&padding) == -12 && padding.end && padding.allocations == 1 && padding.releases == 0);
    Queue refusal = {.ack = 1, .fail_put = -55};
    assert(activate(&refusal) == 0 && refusal.writes == 2 && refusal.releases == 1 && refusal.published == 1);
}
