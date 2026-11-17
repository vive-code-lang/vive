/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include "audio_mix.h"

typedef struct {
    unsigned held, released, requested, stopped, channels;
    int64_t output_status, read_status, delivery;
    int queued[2], ack, published;
    bool allocate, discarded;
} Graph;

static Graph *graph(uint64_t ctx) { return (Graph *)(uintptr_t)ctx; }
bool vml_output_status(uint64_t ctx, uint64_t *out) { *out = graph(ctx)->output_status; return true; }
bool vml_stop(uint64_t ctx, uint64_t i, uint64_t code) { graph(ctx)->stopped |= 1U << i; return true; }
bool vml_state(uint64_t ctx, uint64_t i, uint64_t *queued, uint64_t *held)
{
    *queued = graph(ctx)->queued[i];
    *held = graph(ctx)->held & (1U << i);
    return true;
}
bool vml_available(uint64_t ctx, uint64_t i, uint64_t n, uint64_t *yes)
{
    *yes = graph(ctx)->queued[i] >= n;
    return true;
}
bool vml_consume(uint64_t ctx, uint64_t i, uint64_t n, uint64_t *ret)
{
    Graph *g = graph(ctx);
    *ret = g->read_status;
    if (*ret == 1) {
        g->held |= 1U << i;
        g->queued[i] -= n;
    }
    return true;
}
bool vml_shape(uint64_t ctx, uint64_t *samples, uint64_t *planes)
{
    *samples = 4; *planes = 3;
    return true;
}
bool vml_new(uint64_t ctx, uint64_t n) { assert(n == 4); return graph(ctx)->allocate; }
bool vml_channel(uint64_t ctx, uint64_t i)
{
    assert(i == graph(ctx)->channels++);
    return true;
}
bool vml_release(uint64_t ctx, uint64_t i)
{
    assert(graph(ctx)->held & (1U << i));
    graph(ctx)->held ^= 1U << i;
    graph(ctx)->released |= 1U << i;
    return true;
}
bool vml_discard(uint64_t ctx) { graph(ctx)->discarded = true; return true; }
bool vml_deliver(uint64_t ctx, uint64_t *status) { *status = graph(ctx)->delivery; return true; }
bool vml_ack(uint64_t ctx, uint64_t i, uint64_t *code, uint64_t *pts)
{
    *code = (uint64_t)-77; *pts = 31;
    return graph(ctx)->ack == (int)i;
}
bool vml_publish(uint64_t ctx, uint64_t code, uint64_t pts)
{
    assert((int64_t)code == -77 && pts == 31);
    graph(ctx)->published++;
    return true;
}
bool vml_wanted(uint64_t ctx, uint64_t *yes) { *yes = 1; return true; }
bool vml_request(uint64_t ctx, uint64_t i) { graph(ctx)->requested |= 1U << i; return true; }

static int64_t activate(Graph *g)
{
    uint64_t status;
    assert(vive_amultiply_activate((uintptr_t)g, (uint64_t)-12, &status));
    return (int64_t)status;
}

int main(void)
{
    Graph closed = {.output_status = -1};
    assert(activate(&closed) == 0 && closed.stopped == 3);
    Graph read_error = {.queued = {4, 6}, .read_status = -9};
    assert(activate(&read_error) == -9 && read_error.held == 0);
    Graph stalled = {.queued = {0, 6}, .ack = -1};
    assert(activate(&stalled) == 0 && stalled.requested == 1);
    Graph end = {.queued = {6, 0}, .ack = 1};
    assert(activate(&end) == 0 && end.published == 1 && end.requested == 0);
    Graph pair = {.queued = {4, 6}, .read_status = 1, .ack = -1};
    assert(activate(&pair) == -12 && pair.held == 3 && pair.released == 0);
    pair.allocate = true;
    pair.delivery = -8;
    assert(activate(&pair) == -8 && pair.held == 0 && pair.released == 3 && pair.channels == 3);
}
