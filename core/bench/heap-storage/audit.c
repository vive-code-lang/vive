#include "observer.h"

static uint64_t n, cap, extra, mode, phase, original_reads, retained, empty_views;
static const void *seen[64], *first_data;
static size_t first_cap;

static void observe_heap(const vv_owner *cells, size_t len, size_t capacity) {
    if (!phase) {
        first_data = cells;
        first_cap = capacity;
    } else if (phase == 1 && (extra == UINT64_MAX || extra <= first_cap - len)) {
        assert(cells == first_data);
        retained += cells != NULL;
    }
    ++phase;
    empty_views += len == 0;
    for (size_t i = 0; i < len; ++i) {
        vv_owner v = cells[i];
        assert(v.len == 2 && live[index_of(v.data)].client);
        uint64_t id = v.data[0];
        assert(id < 64 && v.data[1] == (id ^ 90));
        if (seen[id]) assert(v.data == seen[id]);
        seen[id] = v.data;
        ++original_reads;
    }
}

#include "unit.c"

int main(int argc, char **argv) {
    bool summary = argc == 2 && !strcmp(argv[1], "--summary");
    int denied;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",
                 &n, &cap, &extra, &mode, &denied) == 5) {
        trace_begin(denied);
        memset(seen, 0, sizeof(seen));
        phase = 0;
        uint64_t h = 0;
        bool ok = vive_storage(n, cap, extra, mode, &h);
        assert(!count);
        if (!summary) trace_print(ok, h);
    }
    if (summary) printf("%" PRIu64 " %" PRIu64 " %" PRIu64 "\n", original_reads, retained, empty_views);
}
