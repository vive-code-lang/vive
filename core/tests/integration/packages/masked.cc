// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "calls.h"
#include <cassert>
#include <initializer_list>
#include <pthread.h>

static thread_local bool request;

extern "C" bool visit_weight(bool (*read)(void *, uint64_t, uint64_t *),
                             void *ctx, uint64_t index, uint64_t *out) {
    int prior;
    assert(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, &prior));
    assert(prior == PTHREAD_CANCEL_DISABLE);
    if (request && index == 0) assert(!pthread_cancel(pthread_self()));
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

#ifdef __GLIBC__
    // Cancellation unwinds the caller only after the output is settled.
    struct Result { bool refuse, released = false; uint64_t value = 42; };
    auto run = +[](void *arg) -> void * {
        auto &r = *static_cast<Result *>(arg);
        struct Scope { bool &done; ~Scope() { done = true; } } scope{r.released};
        vv_buffer_state dst{};
        const uint8_t bytes[] = {7};
        request = true;
        assert(!pthread_setcanceltype(PTHREAD_CANCEL_ASYNCHRONOUS, nullptr));
        if (r.refuse) {
            vive::call_site<&vive_walk> call;
            call(&dst, bytes, 1, 2, 0, &r.value);
        } else {
            vive::bound_call<&vive_walk> call;
            assert(call.bind(&dst, bytes, 1, &r.value));
            call(bytes, 1, 1, 0);
        }
        assert(false);
        return nullptr;
    };
    for (bool refuse : {false, true}) {
        Result r{refuse};
        pthread_t task;
        assert(!pthread_create(&task, nullptr, run, &r));
        assert(!pthread_join(task, nullptr));
        assert(r.released && r.value == (refuse ? 42 : 12));
    }
#endif
}
