#include "payload_trace.h"

static uint64_t *order;
static void payload_released(const uint64_t *words, size_t bytes) {
    assert(bytes == sizeof(*words));
    *order++ = words[0];
}

#include "unit.c"

bool edit_trace(uint64_t op, uint64_t i, uint64_t j, uint64_t k, size_t denied,
                uint64_t *result, uint64_t *free_order) {
    trace_begin(denied);
    order = free_order;
    bool ok = vive_edit(op, i, j, k, result);
    assert(released == created);
    return ok;
}

#ifdef INDEXED_STANDALONE
int main(void) {
    uint64_t result, ids[6];
    for (unsigned op = 0; op < 4; ++op)
        for (unsigned i = 0; i <= 6; ++i)
            for (unsigned j = 0; j <= 6; ++j)
                for (unsigned k = 0; k <= 6; ++k)
                    assert(edit_trace(op, i, j, k, SIZE_MAX, &result, ids));
    for (size_t n = 0; n < 7; ++n)
        assert(!edit_trace(0, 2, 0, 0, n, &result, ids));
}
#endif
