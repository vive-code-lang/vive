#include "../owned-vector/owner_trace.h"
#include "vive_core.h"

static uint64_t n, cap, extra, mode, phase, original_reads, retained, empty_views;
static const void *seen[64], *first_data;
static size_t first_cap;

static bool inspect(vv_slice *out, const void *data, size_t len, uint64_t start,
                    uint64_t amount, size_t stride) {
    unsigned calls = attempts, drops = n_events;
    assert(start == 0 && amount == len && stride == sizeof(vv_owner));
    bool ok = vv_slice_open(out, data, len, start, amount, stride);
    assert(ok && out->len == len && out->data == (len ? data : NULL));
    assert(calls == attempts && drops == n_events);
    if (!phase) {
        first_data = data;
        first_cap = data ? live[index_of((void *)data)].bytes / stride : 0;
    } else if (phase == 1 && (extra == UINT64_MAX || extra <= first_cap - len)) {
        assert(data == first_data);
        retained += data != NULL;
    }
    ++phase;
    empty_views += len == 0;
    const vv_owner *owners = data;
    for (size_t i = 0; i < len; ++i) {
        vv_owner v = owners[i];
        assert(v.len == 2 && live[index_of(v.data)].client);
        uint64_t id = v.data[0];
        assert(id < 64 && v.data[1] == (id ^ 90));
        if (seen[id]) assert(v.data == seen[id]);
        seen[id] = v.data;
        ++original_reads;
    }
    return ok;
}

#define vv_slice_open inspect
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
