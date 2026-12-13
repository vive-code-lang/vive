/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <pthread.h>
#include "runtime.h"
#include "vive_borrowed.c"

bool vive_masked(const uint64_t *, size_t, uint64_t *);
int __real_pthread_join(pthread_t, void **);

static bool request;
static uint64_t data = 713, result = 93;
static unsigned joins;

static int current(void) {
    int prior;
    assert(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, &prior));
    assert(!pthread_setcancelstate(prior, NULL));
    return prior;
}

bool mask_pause(uint64_t value) {
    assert(value == 71 && current() == PTHREAD_CANCEL_DISABLE);
    if (request) {
        assert(!pthread_cancel(pthread_self()));
        pthread_testcancel();
    }
    return true;
}

int __wrap_pthread_join(pthread_t thread, void **out) {
    assert(current() == PTHREAD_CANCEL_DISABLE);
    ++joins;
    return __real_pthread_join(thread, out);
}

static void *invoke(void *unused) {
    (void)unused;
    assert(vive_masked(&data, 1, &result));
    pthread_testcancel();
    return NULL;
}

int main(void) {
    const int states[] = { PTHREAD_CANCEL_ENABLE, PTHREAD_CANCEL_DISABLE };
    for (size_t i = 0; i < 2; ++i) {
        int prior = states[i];
        assert(!pthread_setcancelstate(prior, NULL));
        result = 93;
        vv_rt_allocation_policy.fail_all = true;
        assert(!vive_masked(&data, 1, &result) && result == 93 && current() == prior);
        vv_rt_allocation_policy.fail_all = false;
        assert(!vive_masked(&data, 0, &result) && result == 93 && current() == prior);
        assert(vive_masked(&data, 1, &result) && result == data && current() == prior);
        struct vive_borrowed_result r = vive_borrowed();
        assert(r.ok && r.f0 == 1 && current() == prior);
    }
    assert(joins == 2);
    request = true;
    result = 93;
    pthread_t task;
    void *status;
    assert(!pthread_create(&task, NULL, invoke, NULL));
    assert(!__real_pthread_join(task, &status));
    assert(status == PTHREAD_CANCELED && result == data);
    return 0;
}
