// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "../owned-vector/owner_trace.h"
#include "vive_core.h"

static void observe_heap(const vv_owner *cells, size_t len, size_t capacity);

/* The probes open a child of the actual heap_as_slice result. */
static bool inspect(vv_slice *out, const void *data, size_t len, uint64_t start,
                    uint64_t amount, size_t stride) {
    unsigned allocated = attempts, dropped = n_events;
    assert(start == 0 && amount == len && stride == sizeof(vv_owner));
    bool ok = vv_slice_open(out, data, len, start, amount, stride);
    assert(ok && out->len == len && out->data == data);
    assert(allocated == attempts && dropped == n_events);
    if (!len) {
        /* An empty view has no address. Only the reserved backing may remain. */
        assert(!data && count <= 1);
        if (count) data = live[0].ptr;
    }
    size_t capacity = 0;
    if (data) {
        struct block b = live[index_of((void *)data)];
        assert(!b.client && b.bytes % stride == 0);
        capacity = b.bytes / stride;
    }
    assert(len <= capacity);
    observe_heap(data, len, capacity);
    return ok;
}

#define vv_slice_open inspect
