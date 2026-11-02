#define VIVE_OWNER_TRACE_CAPACITY 4096
#include "../owned-vector/owner_trace.h"

static struct origin {
    int leaf, phase;
    size_t bytes;
    bool allocated, freed, offered;
} origin[trace_capacity];
static int leaf, phase, deny_in_split;
static unsigned begin_attempt, op_attempts, opened, before_count, after_count;

static void allocated(unsigned id, void *ptr, size_t bytes) {
    if (!ptr) return;
    assert(id < trace_capacity);
    origin[id] = (struct origin){leaf, 0, bytes, true, false, phase == 6};
}
static void retired(unsigned id) {
    assert(origin[id].allocated && !origin[id].freed);
    origin[id].freed = true;
    origin[id].phase = phase;
}
static void *allocate(size_t bytes, bool client, bool zero) {
    unsigned id = attempts;
    void *p = fresh(bytes, client, zero);
    allocated(id, p, bytes);
    return p;
}
static void tracked_free(void *ptr) {
    if (ptr) retired(live[index_of(ptr)].attempt);
    release(ptr);
}
static void *tracked_move(void *old, size_t bytes) {
    unsigned id = attempts;
    unsigned old_id = old ? live[index_of(old)].attempt : 0;
    void *p = move(old, bytes);
    if (old && p) retired(old_id);
    allocated(id, p, bytes);
    return p;
}

#undef VV_MALLOC
#undef VV_CALLOC
#undef VV_REALLOC
#undef VV_FREE
#define VV_MALLOC(n) allocate((n), true, false)
#define VV_CALLOC(n,s) allocate((n)*(s), false, true)
#define VV_REALLOC tracked_move
#define VV_FREE tracked_free
#include "owner_unit.c"

bool page_marker(uint64_t kind, uint64_t index) {
    leaf = kind == 1 ? (int)index : -1;
    phase = kind == 1 ? 0 : (int)kind;
    if (kind == 7) before_count = (unsigned)index;
    if (kind == 8) after_count = (unsigned)index;
    if (kind == 2) {
        begin_attempt = attempts;
        deny = deny_in_split < 0 ? UINT32_MAX : begin_attempt + (unsigned)deny_in_split;
    } else if (kind == 3) {
        op_attempts = attempts - begin_attempt;
        opened = (unsigned)index;
        deny = UINT32_MAX;
    }
    return true;
}

int main(void) {
    uint64_t n, q, width, reverse;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",
                 &n, &q, &width, &reverse, &deny_in_split) == 5) {
        uint64_t digest = 0;
        trace_begin(-1);
        memset(origin, 0, sizeof(origin));
        leaf = -1;
        phase = 0;
        opened = UINT32_MAX;
        bool ok = vive_owner_pages(n, q, width, reverse, &digest);
        assert(ok && !count && opened <= 1 && attempts <= trace_capacity);
        printf("%u %u %u %" PRIu64, opened, begin_attempt, op_attempts, digest);
#ifdef ONLINE_OWNER
        printf(" %u %u", before_count, after_count);
#endif
        for (unsigned i = 0; i < attempts; ++i) {
            if (!origin[i].allocated) continue;
            assert(origin[i].freed);
            if (origin[i].leaf >= 0)
                printf(" %u:%d:%zu:%d", i, origin[i].leaf, origin[i].bytes, origin[i].phase);
        }
        printf(" |");
        for (unsigned i = 0; i < n_events; ++i) {
            unsigned id = events[i].attempt;
            printf(" %u:%" PRIu64 ":%d", id, events[i].head, origin[id].phase);
#ifdef ONLINE_OWNER
            printf(":%u", origin[id].offered);
#endif
        }
        putchar('\n');
    }
}
