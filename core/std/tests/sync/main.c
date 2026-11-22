/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <errno.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>

bool vive_store(uint64_t depth, uint64_t n, uint64_t *count);
bool vive_outcomes(uint64_t left, uint64_t right, uint64_t *result);
bool vive_cancel(uint64_t *result);
bool vive_compute(uint64_t seed, uint64_t *result);
bool vive_settle(uint64_t seed, uint64_t *result);
bool vive_sum_byte(uint64_t input, uint64_t *result);
bool vive_pair(uint64_t success, uint64_t *result);
bool vive_after_error(uint64_t n, uint64_t *result);

#ifdef REFUSE_LAUNCH
int refuse_launch(pthread_t *thread, const pthread_attr_t *attr,
                  void *(*start)(void *), void *args) {
    return EAGAIN;
}
#endif

int main(void) {
    uint64_t n = 99;
#ifdef REFUSE_LAUNCH
    assert(!vive_store(1, 10, &n) && n == 99);
    assert(vive_outcomes(0, 0, &n) && n == 10 - UINT64_C(29));
    assert(vive_cancel(&n) && n == 0);
    assert(vive_pair(1, &n) && n == 1);
    assert(vive_settle(13, &n) && n == 13);
#else
    assert(vive_store(3, 1000, &n) && n == 8000);
    assert(vive_outcomes(0, 0, &n) && n == 39);
    assert(vive_outcomes(0, 1, &n) && n == 19);
    assert(vive_outcomes(1, 0, &n) && n == 290);
    assert(vive_outcomes(1, 1, &n) && n == 23);
    assert(vive_sum_byte(255, &n) && n == 512);
    assert(vive_cancel(&n) && n == 8);
    assert(vive_compute(10, &n) && n == 42);
    assert(vive_settle(13, &n) && n == 27);
    assert(vive_pair(1, &n) && n == 20);
    assert(vive_pair(0, &n) && n == 43);
    assert(vive_after_error(2, &n) && n == 13);
    assert(vive_after_error(11, &n) && n == 32);
#endif
}
