#include "../heap-storage/observer.h"

static uint64_t n, before[trace_capacity], seen[trace_capacity];
static unsigned initial_attempt[trace_capacity], released[trace_capacity];
static unsigned snapshots, calls;
static const vv_owner *backing;

static void observe_heap(const vv_owner *cells, size_t len, size_t capacity) {
    assert(capacity == n + 2);
    if (snapshots == 0) {
        assert(len == n);
        backing = cells;
    } else {
        assert(snapshots == 1 && cells == backing);
    }
    for (size_t i = 0; i < len; ++i) {
        const vv_owner *v = &cells[i];
        assert(v->len == 2 && v->data[1] == (v->data[0] ^ 90));
        struct block b = live[index_of(v->data)];
        assert(b.client);
        if (i) assert(cells[(i - 1) / 2].data[0] >= v->data[0]);
        if (!snapshots) {
            before[i] = v->data[0];
            initial_attempt[i] = b.attempt;
        } else {
            size_t j = 0;
            while (j < n && initial_attempt[j] != b.attempt) ++j;
            assert(j < n && before[j] == v->data[0]);
        }
    }
    ++snapshots;
}

#ifndef PRISTINE
static void predicate_site(const vv_owner *v) {
    assert(snapshots == 1 && calls < n);
    size_t i = n - 1 - calls;
    assert(v == backing + i && v->data[0] == before[i]);
    assert(live[index_of(v->data)].attempt == initial_attempt[i]);
    seen[calls] = v->data[0];
    released[calls++] = n_events;
}
#endif

#include "unit.c"

int main(void) {
    uint64_t shape, limit, mode;
    int denied;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",
                 &n, &shape, &limit, &mode, &denied) == 5) {
        trace_begin(denied);
        snapshots = calls = 0;
        uint64_t h = 0;
        bool ok = vive_retain(n, shape, limit, mode, &h);
        assert(!count && snapshots == (ok ? 2 : 0));
        printf("%d %" PRIu64 " %u|", ok, h, attempts);
        for (size_t i = 0; ok && i < n; ++i)
            printf("%s%" PRIu64, i ? "," : "", before[i]);
        putchar('|');
        for (size_t i = 0; i < calls; ++i)
            printf("%s%" PRIu64 ":%u", i ? "," : "", seen[i], released[i]);
        putchar('|');
        for (size_t i = 0; i < n_events; ++i)
            printf("%s%u:%" PRIu64, i ? "," : "", events[i].attempt, events[i].head);
        putchar('\n');
    }
}
