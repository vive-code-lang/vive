#include "../owned-vector/owner_trace.h"
#include "vive_core.h"

struct item { uint64_t tag; vv_owner box; };
static struct { unsigned attempt; size_t position; } takes[128];
static unsigned n_takes;
static const void *original[64];

static unsigned resident(vv_slots *slots, size_t pos) {
    struct item item;
    memcpy(&item, (unsigned char *)slots->data + pos * sizeof item, sizeof item);
    struct block block = live[index_of(item.box.data)];
    assert(block.client && block.bytes == 16 && item.box.len == 2);
    assert(item.tag == item.box.data[0] && (item.tag ^ 90) == item.box.data[1]);
    assert(!original[block.attempt] || original[block.attempt] == item.box.data);
    original[block.attempt] = item.box.data;
    return block.attempt;
}

static void occupy(vv_slots *slots, size_t pos) {
    assert(!slots->used[pos]);
    resident(slots, pos);
    vv_slots_occupy(slots, pos);
}

static void record_take(vv_slots *slots, size_t pos) {
    assert(slots->used[pos] && n_takes < 128);
    takes[n_takes].attempt = resident(slots, pos);
    takes[n_takes++].position = pos;
}

static void vacate(vv_slots *slots, size_t pos) {
    record_take(slots, pos);
    vv_slots_vacate(slots, pos);
}

/* Wrapped growth lifts a contiguous run without individual takes. */
static bool move_within(vv_slots *slots, uint64_t first, uint64_t stop, uint64_t dest, size_t stride) {
    unsigned start = n_takes;
    for (size_t i = first; i < stop; ++i) record_take(slots, i);
    bool moved = vv_slots_move_within(slots, first, stop, dest, stride);
    assert(moved);
    for (size_t j = 0; j < stop - first; ++j) {
        assert(vv_slots_has(slots, dest + j));
        assert(resident(slots, dest + j) == takes[start + j].attempt);
    }
    return moved;
}

#define vv_slots_move_within move_within
#define vv_slots_occupy occupy
#define vv_slots_vacate vacate
#include "unit.c"

int main(void) {
    uint64_t cap, n, front, count, first, second;
    int denied;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",
                 &cap, &n, &front, &count, &first, &second, &denied) == 7) {
        trace_begin(denied);
        memset(original, 0, sizeof original);
        n_takes = 0;
        uint64_t h = 0;
        bool ok = vive_insert_trace(cap, n, front, count, first, second, &h);
        trace_print(ok, h);
        for (unsigned i = 0; i < n_takes; ++i)
            printf("%s%u,%zu", i ? " " : "", takes[i].attempt, takes[i].position);
        puts("");
    }
}
