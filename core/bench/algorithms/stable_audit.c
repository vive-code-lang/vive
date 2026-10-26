#include "payload_trace.h"

static uint64_t *order;
static void payload_released(const uint64_t *words, size_t bytes) {
    assert(bytes == 2 * sizeof(*words) && words[1] == (words[0] ^ 90));
    *order++ = words[0];
}

#include "unit.c"

bool stable_trace(uint64_t n, uint64_t mode, size_t denied, uint64_t *digest, uint64_t *ids) {
    trace_begin(denied);
    order = ids;
    bool ok = vive_stable(n, mode, digest);
    assert(released == created);
    return ok;
}

#ifdef STABLE_STANDALONE
int main(void) {
    uint64_t ids[129], result;
    for (unsigned n = 0; n <= 129; ++n)
        for (unsigned m = 0; m < 4; ++m)
            assert(stable_trace(n, m, SIZE_MAX, &result, ids));
    for (size_t deny = 0; deny < 20; ++deny) {
        bool ok = stable_trace(17, 0, deny, &result, ids);
        assert(ok == (deny >= 18));
    }
}
#endif
