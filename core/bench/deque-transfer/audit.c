#include "../owned-vector/owner_trace.h"
#include "vive_core.h"

struct held { uint64_t tag; vv_owner box; };
static const void *original[128];
static uint64_t first_inserts, moved_inserts, vacant_reads, growths, refusals;
static uint64_t reuse_tag, refill_count;
static unsigned visits;
static uintptr_t donor_data, donor_used;
static unsigned donor_attempt;
static size_t donor_cap;

static struct held resident(const vv_slots *ring, size_t i) {
    struct held item;
    memcpy(&item, (const unsigned char *)ring->data + i * sizeof(item), sizeof(item));
    assert(item.tag < 128 && item.box.len == 2);
    assert(item.box.data[0] == item.tag && item.box.data[1] == (item.tag ^ 90));
    assert(live[index_of(item.box.data)].client);
    return item;
}

static void observe_put(vv_slots *ring, size_t i) {
    assert(!ring->used[i]);
    struct held item = resident(ring, i);
    if (original[item.tag]) {
        assert(original[item.tag] == item.box.data);
        ++moved_inserts;
    } else {
        original[item.tag] = item.box.data;
        ++first_inserts;
    }
    if (item.tag == reuse_tag) {
        ++visits;
        if (visits == 1) {
            donor_data = (uintptr_t)ring->data;
            donor_used = (uintptr_t)ring->used;
            donor_attempt = live[index_of(ring->data)].attempt;
            donor_cap = ring->cap;
        } else if (visits == 2) {
            assert((uintptr_t)ring->data != donor_data);
        } else {
            assert(visits == 3 && (uintptr_t)ring->data == donor_data && (uintptr_t)ring->used == donor_used);
            assert(ring->cap == donor_cap);
            assert(live[index_of(ring->data)].attempt == donor_attempt);
            ++refill_count;
        }
    }
    vv_slots_occupy(ring, i);
}

static void observe_take(vv_slots *ring, size_t i) {
    assert(ring->used[i]);
    struct held item = resident(ring, i);
    assert(original[item.tag] == item.box.data);
    ++vacant_reads;
    vv_slots_vacate(ring, i);
}

static bool observe_reserve(vv_slots *ring, uint64_t requested, size_t stride) {
    size_t cap = ring->cap, len = ring->len;
    uintptr_t data = (uintptr_t)ring->data, used = (uintptr_t)ring->used;
    struct held items[64];
    bool occupied[64];
    assert(cap <= 64 && requested > cap && stride == sizeof(struct held));
    for (size_t i = 0; i < cap; ++i) {
        occupied[i] = ring->used[i] != 0;
        if (occupied[i]) items[i] = resident(ring, i);
    }
    bool ok = vv_slots_reserve(ring, requested, stride);
    assert(ring->len == len);
    if (ok) {
        ++growths;
        assert(ring->cap == requested && (uintptr_t)ring->data != data);
        for (size_t i = cap; i < ring->cap; ++i) assert(!ring->used[i]);
    } else {
        ++refusals;
        assert(ring->cap == cap && (uintptr_t)ring->data == data && (uintptr_t)ring->used == used);
    }
    for (size_t i = 0; i < cap; ++i) {
        assert((ring->used[i] != 0) == occupied[i]);
        if (!occupied[i]) continue;
        struct held item = resident(ring, i);
        assert(item.tag == items[i].tag && item.box.data == items[i].box.data);
    }
    return ok;
}

/* Only the calls in the generated client are observed. The helpers above
   delegate to the actual runtime and inspect its original storage. */
#define vv_slots_occupy observe_put
#define vv_slots_vacate observe_take
#define vv_slots_reserve observe_reserve
static bool observe_run(vv_slots *ring, uint64_t first, uint64_t stop, uint64_t dest, size_t stride) {
    struct held source[64];
    assert(first <= stop && stop <= ring->cap && ring->cap <= 64);
    assert(dest <= ring->cap && stop - first <= ring->cap - dest && stride == sizeof(struct held));
    for (size_t i = 0; i < stop - first; ++i) {
        assert(ring->used[first+i]);
        source[i] = resident(ring, first+i);
    }
    size_t before = ring->len;
    assert(vv_slots_move_within(ring, first, stop, dest, stride));
    assert(ring->len == before);
    for (size_t i = 0; i < stop - first; ++i) {
        assert(ring->used[dest+i]);
        struct held moved = resident(ring, dest+i);
        assert(moved.tag == source[i].tag && moved.box.data == source[i].box.data);
        assert(original[moved.tag] == moved.box.data);
    }
    moved_inserts += stop - first;
    vacant_reads += stop - first;
    return true;
}
#define vv_slots_move_within observe_run
#include "unit.c"

int main(int argc, char **argv) {
    bool summary = argc == 2 && strcmp(argv[1], "--summary") == 0;
    uint64_t cap, n, m, front_a, front_b, mode, arg;
    int deny_at;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64
                 " %" SCNu64 " %" SCNu64 " %d", &cap, &n, &m, &front_a, &front_b,
                 &mode, &arg, &deny_at) == 8) {
        trace_begin(deny_at);
        memset(original, 0, sizeof(original));
        reuse_tag = mode == 3 ? 100 + (front_b == m ? 0 : m - 1) : UINT64_MAX;
        visits = 0;
        uint64_t h = 0;
        bool ok = vive_transfer(cap, n, m, front_a, front_b, mode, arg, &h);
        assert(count == 0);
        if (!summary) trace_print(ok, h);
    }
    if (summary) printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
                        first_inserts, moved_inserts, vacant_reads, growths, refusals, refill_count);
}
