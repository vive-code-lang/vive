#include "../owned-vector/owner_trace.h"
#include "vive_core.h"

static uintptr_t bank, flags;
static size_t capacity;
static const void *original[64];
static uint64_t n, mode, insertions, removals, head_resets;

static bool reserve(vv_slots *ring, uint64_t requested, size_t stride) {
    assert(!ring->data && !bank && stride == sizeof(vv_owner));
    bool ok = vv_slots_reserve(ring, requested, stride);
    if (ok) {
        bank = (uintptr_t)ring->data;
        flags = (uintptr_t)ring->used;
        capacity = ring->cap;
    }
    return ok;
}

static vv_owner resident(vv_slots *ring, size_t i) {
    assert((uintptr_t)ring->data == bank && (uintptr_t)ring->used == flags && ring->cap == capacity);
    vv_owner item;
    memcpy(&item, (unsigned char *)ring->data + i * sizeof(item), sizeof(item));
    assert(item.len == 2 && item.data[0] < 64 && item.data[1] == (item.data[0] ^ 90));
    assert(live[index_of(item.data)].client);
    return item;
}

/* vv_slots_init calls reserve inside the real header. Capture the initial
   bank at the first insertion and reject any later capacity growth. */
static void put(vv_slots *ring, size_t i) {
    if (!bank) {
        bank = (uintptr_t)ring->data;
        flags = (uintptr_t)ring->used;
        capacity = ring->cap;
    }
    vv_owner item = resident(ring, i);
    assert(!ring->used[i] && !original[item.data[0]]);
    original[item.data[0]] = item.data;
    if (item.data[0] == n && (mode == 1 || mode == 2)) {
        assert(i == 0);
        ++head_resets;
    }
    ++insertions;
    vv_slots_occupy(ring, i);
}

static void take(vv_slots *ring, size_t i) {
    vv_owner item = resident(ring, i);
    assert(ring->used[i] && original[item.data[0]] == item.data);
    ++removals;
    vv_slots_vacate(ring, i);
}

#define vv_slots_reserve reserve
#define vv_slots_occupy put
#define vv_slots_vacate take
#include "unit.c"

int main(int argc, char **argv) {
    bool summary = argc == 2 && !strcmp(argv[1], "--summary");
    uint64_t pivot, limit;
    int denied;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",
                 &n, &pivot, &limit, &mode, &denied) == 5) {
        bank = flags = capacity = 0;
        memset(original, 0, sizeof(original));
        trace_begin(denied);
        uint64_t h = 0;
        bool ok = vive_suffix(n, pivot, limit, mode, &h);
        assert(count == 0);
        if (!summary) trace_print(ok, h);
    }
    if (summary) printf("%" PRIu64 " %" PRIu64 " %" PRIu64 "\n", insertions, removals, head_resets);
}
