// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "calls.h"
#include <cassert>
#include <pthread.h>

extern "C" bool visit_weight(bool (*read)(void *, uint64_t, uint64_t *),
                             void *ctx, uint64_t index, uint64_t *out) {
    int prior;
    assert(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, &prior));
    assert(prior == PTHREAD_CANCEL_DISABLE);
    return read(ctx, index, out);
}

int main() {
    vv_buffer_state dst{};
    const uint8_t weights[] = {7, 9};
    uint64_t value;
    vive::bound_call<&vive_walk> walk;
    vive::call_site<&vive_walk> site;
    assert(walk.bind(&dst, weights, 2, &value));
    assert(walk(weights, 2, 2, 0x3f800000) && value == 0x80000024);
    assert(!walk(weights, 2, 3, 0) && value == 0x80000024);
    int prior;
    assert(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, &prior));
    assert(prior == PTHREAD_CANCEL_ENABLE);
    assert(site(&dst, weights, 2, 1, 0, &value) && value == 12);
    assert(!vive_walk(&dst, weights, 2, 3, 0, &value) && value == 12);
    assert(!pthread_setcancelstate(PTHREAD_CANCEL_ENABLE, &prior));
    assert(prior == PTHREAD_CANCEL_DISABLE);
}
