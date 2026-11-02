#include "../owned-vector/owner_trace.h"
#include "vive_core.h"

static const vv_owner *ring, *original[trace_capacity];
static const uint64_t *payload[trace_capacity];
static const unsigned char *occupancy;
static size_t nreads;
static struct { uint64_t tag; size_t pos; } reads[trace_capacity];

static void occupy(vv_slots *s, size_t i) {
    const vv_owner *data = s->data;
    const vv_owner *item = &data[i];
    assert(!s->used[i] && item->len == 2 && live[index_of(item->data)].client);
    const uint64_t tag = item->data[0];
    assert(tag < trace_capacity && item->data[1] == (tag ^ 90) && !original[tag]);
    if (!ring) { ring = data; occupancy = s->used; }
    assert(data == ring && s->used == occupancy);
    original[tag] = item;
    payload[tag] = item->data;
    vv_slots_occupy(s, i);
}

/* At the checked read_range_item entry, inspect the actual borrowed cell. */
static void observe_returned(const vv_owner *item) {
    const uint64_t tag = item->data[0];
    assert(tag < trace_capacity && item == original[tag] && item->data == payload[tag]);
    assert(item->len == 2 && item->data[1] == (tag ^ 90));
    assert(live[index_of(item->data)].client && occupancy[item - ring]);
    assert(nreads < trace_capacity);
    reads[nreads].tag = tag;
    reads[nreads++].pos = (size_t)(item - ring);
}

#define vv_slots_occupy occupy
#include "unit.c"

int main(void) {
    uint64_t capacity, n, front, start, stop, mode;
    int denied;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",
                 &capacity, &n, &front, &start, &stop, &mode, &denied) == 7) {
        trace_begin(denied);
        memset(original, 0, sizeof original);
        ring = NULL;
        nreads = 0;
        uint64_t h = 0;
        bool ok = vive_range(capacity, n, front, start, stop, mode, &h);
        trace_print(ok, h);
        for (size_t i = 0; i < nreads; ++i)
            printf("%s%" PRIu64 ",%zu", i ? " " : "", reads[i].tag, reads[i].pos);
        putchar('\n');
    }
}
