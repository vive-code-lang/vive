#include "../owned-vector/owner_trace.h"
#include "unit.c"

#ifdef OBSERVE_FLAT
static struct block prior[trace_capacity];
static unsigned before_count, before_events, before_attempts, checkpoints;

bool flatten_checkpoint(uint64_t phase) {
    if (phase == 1) {
        before_count = count;
        before_events = n_events;
        before_attempts = attempts;
        memcpy(prior, live, count * sizeof(*live));
    } else {
        assert(phase == 2 && count == before_count && n_events == before_events && attempts == before_attempts);
        for (unsigned i = 0; i < count; ++i) {
            assert(live[i].ptr == prior[i].ptr && live[i].bytes == prior[i].bytes);
            assert(live[i].attempt == prior[i].attempt && live[i].client == prior[i].client);
        }
    }
    ++checkpoints;
    return true;
}
#endif

int main(void) {
    uint64_t width, rows, cap, bad, deny_at;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64, &width, &rows, &cap, &bad, &deny_at)==5) {
        uint64_t storage[8] = {UINT64_MAX, 0, 0, 0, 0, 0, 0, UINT64_MAX};
        uint64_t result = 0;
        trace_begin(deny_at == UINT64_MAX ? -1 : (int)deny_at);
#ifdef OBSERVE_FLAT
        checkpoints = 0;
#endif
        bool ok = vive_flatten((uint8_t *)(storage+1), 48, width, rows, cap, bad, &result);
        assert(!count && storage[0] == UINT64_MAX && storage[7] == UINT64_MAX);
#ifdef OBSERVE_FLAT
        assert(checkpoints == (ok ? 2u : 0u));
#endif
        printf("%u %" PRIu64 " %u", ok, result, attempts);
        for (unsigned i = 1; i <= 6; ++i) printf(" %" PRIu64, storage[i]);
        for (unsigned i = 0; i < n_events; ++i) printf(" %u:%" PRIu64, events[i].attempt, events[i].head);
        putchar('\n');
    }
}
