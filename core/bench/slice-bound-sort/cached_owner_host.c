#define VIVE_OWNER_TRACE_CAPACITY 2048
#include "../owned-vector/owner_trace.h"

enum { ticket_tag = 4096, settlement_tag = 8192 };
static unsigned phase, begin, end, denied_offset, original[trace_capacity];
static unsigned projected[trace_capacity], calls, settled[trace_capacity], settlements;

static void drop_traced(void *p) {
    if (p && live[index_of(p)].client) {
        uint64_t id = ((uint64_t *)p)[0];
        if (id < ticket_tag) {
            assert(phase == 2 && original[id] == live[index_of(p)].attempt);
        } else {
            assert(phase == 1);
        }
    }
    release(p);
}
#undef VV_FREE
#define VV_FREE drop_traced
#include "unit.c"

bool sort_owner_phase(uint64_t point) {
    if (point >= settlement_tag) {
        assert(phase == 1 && settlements < trace_capacity);
        settled[settlements++] = (unsigned)(point - settlement_tag);
    } else if (point >= ticket_tag) {
        assert(phase == 1 && calls < trace_capacity);
        projected[calls++] = (unsigned)(point - ticket_tag);
    } else if (point == 1) {
        phase = 1;
        begin = attempts;
        calls = 0;
        settlements = 0;
        if (denied_offset != UINT32_MAX) deny = begin + denied_offset;
        for (unsigned i = 0; i < count; ++i) if (live[i].client) {
            unsigned id = ((uint64_t *)live[i].ptr)[0];
            assert(id > 0 && id < trace_capacity);
            original[id] = live[i].attempt;
        }
    } else {
        assert(point == 2 && phase == 1);
        for (unsigned i = 0; i < count; ++i)
            if (live[i].client) assert(((uint64_t *)live[i].ptr)[0] < ticket_tag);
        phase = 2;
        end = attempts;
        deny = UINT32_MAX;
    }
    return true;
}

int main(void) {
    uint64_t n, cut, half, shape, rev, block, result;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %u",
                 &n, &cut, &half, &shape, &rev, &block, &denied_offset) == 7) {
        trace_begin(-1);
        phase = 0;
        assert(vive_cached_sort(n, cut, half, shape, rev, block, &result));
        assert(phase == 2 && count == 0 && end == attempts);
        printf("%" PRIu64 " %u %u |", result, begin, end - begin);
        for (unsigned i = 0; i < calls; ++i) printf(" %u", projected[i]);
        printf(" |");
        for (unsigned i = 0; i < n_events; ++i) if (events[i].head < ticket_tag)
            printf(" %u:%" PRIu64, events[i].attempt, events[i].head);
        printf(" |");
        for (unsigned i = 0; i < n_events; ++i) if (events[i].head >= ticket_tag)
            printf(" %u:%" PRIu64, events[i].attempt, events[i].head - ticket_tag);
        printf(" |");
        for (unsigned i = 0; i < settlements; ++i) printf(" %u", settled[i]);
        putchar('\n');
    }
}
