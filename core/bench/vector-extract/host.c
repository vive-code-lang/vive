#include "../owned-vector/owner_trace.h"
#include "vive_core.h"

static const vv_owner *backing;
static uint64_t n;
static unsigned snapshots, visited, kept;
static unsigned visit_ids[trace_capacity], kept_ids[trace_capacity];
static uint64_t visit_tags[trace_capacity];

static struct block original(const vv_owner *item) {
    struct block b = live[index_of(item->data)];
    assert(b.client && b.bytes == 16 && item->len == 2);
    assert(item->data[1] == (item->data[0] ^ 90));
    return b;
}

static bool snapshot(vv_slice *out, const void *data, size_t len, uint64_t start,
                     uint64_t amount, size_t stride) {
    assert(start == 0 && amount == len && stride == sizeof(vv_owner));
    struct block b = live[index_of((void *)data)];
    assert(!b.client && b.attempt == 0 && b.bytes == (n + 3) * stride);
    const vv_owner *cells = data;
    if (snapshots == 0) {
        backing = cells;
        assert(len == n);
        for (size_t i = 0; i < len; ++i) assert(original(cells + i).attempt == i + 1);
    } else {
        assert(snapshots == 1 && backing == cells);
        kept = len;
        for (size_t i = 0; i < len; ++i) kept_ids[i] = original(cells + i).attempt;
    }
    ++snapshots;
    return vv_slice_open(out, data, len, start, amount, stride);
}

#ifndef PRISTINE
static void record_visit(const vv_owner *item) {
    assert(snapshots == 1 && visited < n);
    visit_ids[visited] = original(item).attempt;
    visit_tags[visited++] = item->data[0];
}
#endif

#define vv_slice_open snapshot
#include "unit.c"

int main(void) {
    uint64_t first, end, limit, mode, stop, shape;
    int deny_id;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64
                 " %" SCNu64 " %" SCNu64 " %d", &n, &first, &end, &limit, &mode,
                 &stop, &shape, &deny_id) == 8) {
        trace_begin(deny_id);
        snapshots = visited = kept = 0;
        uint64_t h = 0;
        bool ok = vive_extract(n, first, end, limit, mode, stop, shape, &h);
        assert(snapshots == (ok ? 2u : 0u));
        for (unsigned i = 0; i < visited; ++i)
            printf("%s%u,%" PRIu64, i ? " " : "", visit_ids[i], visit_tags[i]);
        putchar('|');
        for (unsigned i = 0; i < kept; ++i) printf("%s%u", i ? " " : "", kept_ids[i]);
        putchar('|');
        trace_print(ok, h);
    }
}
