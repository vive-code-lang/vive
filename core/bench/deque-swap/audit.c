#ifdef VIVE_INSERT_TRACE
#define VIVE_OWNER_TRACE_CAPACITY 128
#define run_trace vive_insert_trace
enum { grows = 1 };
#else
#define run_trace vive_swap_trace
enum { grows = 0 };
#endif
#include "../owned-vector/owner_trace.h"
#include "vive_core.h"

struct item { uint64_t tag; vv_owner box; };
static const void *original[trace_capacity], *backing, *used;
static unsigned take_count;
static struct { unsigned id; size_t position; } taken[2 * trace_capacity];

static unsigned resident(const vv_slots *s, size_t i) {
    struct item item;
    memcpy(&item, (const unsigned char *)s->data + i * sizeof item, sizeof item);
    struct block block = live[index_of(item.box.data)];
    assert(item.tag < 64 && item.box.len == 2);
    assert(block.client && block.bytes == 16);
    assert(item.box.data[0] == item.tag && item.box.data[1] == (item.tag ^ 90));
    /* Fixed-capacity histories number residents after the initial backing.
       Growing histories identify all offers by allocation attempt. */
    unsigned id = grows ? block.attempt : block.attempt - 1;
    if (!original[id] && !s->used[i]) original[id] = item.box.data;
    assert(original[id] == item.box.data);
    if (!grows) {
        if (!backing) { backing = s->data; used = s->used; }
        assert(backing == s->data && used == s->used);
    }
    return id;
}

static void occupy(vv_slots *s, size_t i) {
    assert(!s->used[i]);
    resident(s, i);
    vv_slots_occupy(s, i);
}

static void record_take(vv_slots *s, size_t i) {
    assert(s->used[i] && take_count < 2 * trace_capacity);
    taken[take_count].id = resident(s, i);
    taken[take_count++].position = i;
}

static void vacate(vv_slots *s, size_t i) {
    record_take(s, i);
    vv_slots_vacate(s, i);
}

/* Snapshot a shift in vacancy order and a growth relocation in source
   order. Check the identity at each destination after the entire move. */
static bool move_within(vv_slots *s, uint64_t first, uint64_t stop, uint64_t dest, size_t stride) {
    unsigned start = take_count;
    for (size_t j = 0; j < stop - first; ++j)
        record_take(s, dest == first + 1 ? stop - 1 - j : first + j);
    bool moved = vv_slots_move_within(s, first, stop, dest, stride);
    assert(moved);
    for (unsigned k = start; k < take_count; ++k) {
        size_t i = dest + (taken[k].position - first);
        assert(s->used[i] && resident(s, i) == taken[k].id);
    }
    return moved;
}

#define vv_slots_move_within move_within
#define vv_slots_occupy occupy
#define vv_slots_vacate vacate
#include "unit.c"

int main(void) {
    uint64_t cap, n, front, mode, left, right;
    int denied;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",
                 &cap, &n, &front, &mode, &left, &right, &denied) == 7) {
        trace_begin(denied);
        memset(original, 0, sizeof original);
        backing = used = NULL;
        take_count = 0;
        uint64_t h = 0;
        bool ok = run_trace(cap, n, front, mode, left, right, &h);
        trace_print(ok, h);
        for (unsigned i = 0; i < take_count; ++i)
            printf("%s%u,%zu", i ? " " : "", taken[i].id, taken[i].position);
        puts("");
    }
}
