#include "../owned-vector/owner_trace.h"
#include "vive_core.h"

struct ticket { uint64_t rank; vv_owner payload; };
static const void *original[64];
static uint64_t inserted, taken, equal_across_wrap;
static uint64_t pending, reads, last_id, last_index, pending_index;

static struct ticket read_ticket(const vv_slots *ring, size_t i) {
    struct ticket t;
    memcpy(&t, (unsigned char *)ring->data + i * sizeof(t), sizeof(t));
    assert(t.payload.len == 2 && live[index_of(t.payload.data)].client);
    uint64_t id = t.payload.data[0];
    assert(id < 64 && t.rank == 2 * (id / 4) && t.payload.data[1] == (id ^ 90));
    return t;
}

static void finish_read(void) {
    if (pending) {
        ++reads;
        last_id = pending;
        last_index = pending_index;
        pending = 0;
    }
}

static bool has(const vv_slots *ring, uint64_t i) {
    finish_read();
    if (!vv_slots_has(ring, i)) return false;
    struct ticket t = read_ticket(ring, i);
    assert(t.payload.data == original[t.payload.data[0]]);
    pending = t.payload.data[0] + 1;
    pending_index = i;
    return true;
}

static void insert(vv_slots *ring, size_t i) {
    struct ticket t = read_ticket(ring, i);
    assert(!ring->used[i] && !original[t.payload.data[0]]);
    original[t.payload.data[0]] = t.payload.data;
    ++inserted;
    vv_slots_occupy(ring, i);
}

static void take(vv_slots *ring, size_t i) {
    struct ticket t = read_ticket(ring, i);
    assert(ring->used[i] && original[t.payload.data[0]] == t.payload.data);
    if (i + 1 == ring->cap && i != 0 && ring->used[0]) {
        struct ticket successor = read_ticket(ring, 0);
        if (t.payload.data[0] + 1 == successor.payload.data[0] && t.rank == successor.rank)
            ++equal_across_wrap;
    }
    assert(pending == t.payload.data[0] + 1 && pending_index == i);
    pending = 0;
    ++taken;
    vv_slots_vacate(ring, i);
}

#define vv_slots_has has
#define vv_slots_occupy insert
#define vv_slots_vacate take
#include "unit.c"

int main(int argc, char **argv) {
    bool summary = argc == 2 && !strcmp(argv[1], "--summary");
    bool show_reads = argc == 2 && !strcmp(argv[1], "--reads");
    uint64_t n, pivot, query, resident;
    int denied;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",
                 &n, &pivot, &query, &resident, &denied) == 5) {
        trace_begin(denied);
        pending = reads = last_id = last_index = 0;
        memset(original, 0, sizeof(original));
        uint64_t digest = 0;
        bool ok = vive_search(n, pivot, query, resident, &digest);
        assert(count == 0);
        finish_read();
        if (show_reads) printf("%" PRIu64 " %" PRIu64 " %" PRIu64 "\n", reads, last_id, last_index);
        else if (!summary) trace_print(ok, digest);
    }
    if (summary) printf("%" PRIu64 " %" PRIu64 " %" PRIu64 "\n", inserted, taken, equal_across_wrap);
}
