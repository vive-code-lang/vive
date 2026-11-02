#include "../owned-vector/owner_trace.h"
#include "vive_core.h"

struct item { uint64_t tag; vv_owner box; };
static const void *original[64], *backing, *used;
static unsigned take_count;
static struct { unsigned id; size_t position; } taken[64];

static struct item resident(const vv_slots *s, size_t i) {
    struct item item;
    memcpy(&item, (const unsigned char *)s->data + i * sizeof item, sizeof item);
    assert(item.tag < 64 && item.box.len == 2);
    assert(live[index_of(item.box.data)].client);
    assert(item.box.data[0] == item.tag && item.box.data[1] == (item.tag ^ 90));
    return item;
}

/* Each constructed trace allocates its backing before any client payload. */
static unsigned original_id(struct item item) {
    return live[index_of(item.box.data)].attempt - 1;
}

static void occupy(vv_slots *s, size_t i) {
    assert(!s->used[i]);
    struct item item = resident(s, i);
    unsigned id = original_id(item);
    if (original[id]) { assert(original[id] == item.box.data); }
    else { original[id] = item.box.data; }
    if (!backing) { backing = s->data; used = s->used; }
    assert(backing == s->data && used == s->used);
    vv_slots_occupy(s, i);
}

static void vacate(vv_slots *s, size_t i) {
    assert(s->used[i] && backing == s->data && used == s->used);
    struct item item = resident(s, i);
    unsigned id = original_id(item);
    assert(original[id] == item.box.data && take_count < 64);
    taken[take_count].id = id;
    taken[take_count++].position = i;
    vv_slots_vacate(s, i);
}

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
        bool ok = vive_swap_trace(cap, n, front, mode, left, right, &h);
        trace_print(ok, h);
        for (unsigned i = 0; i < take_count; ++i)
            printf("%s%u,%zu", i ? " " : "", taken[i].id, taken[i].position);
        puts("");
    }
}
