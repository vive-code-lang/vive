/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <errno.h>
#include <stdatomic.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>

#ifdef REFUSE_LAUNCH
static _Atomic bool start_one;
static int refuse_launch(pthread_t *thread, const pthread_attr_t *attr,
                         void *(*start)(void *), void *args) {
    if (atomic_exchange(&start_one, false))
        return pthread_create(thread, attr, start, args);
    return EAGAIN;
}
#define pthread_create refuse_launch
#endif

/* A set flag alone cannot distinguish a worker's request from the initial
   request. Count calls through the real provider, including both releases. */
bool vv_atomic_store(uint64_t id, uint64_t next);
bool vv_atomic_release(uint64_t id);
static _Atomic unsigned stores, releases;

static bool counted_store(uint64_t id, uint64_t next) {
    ++stores;
    return vv_atomic_store(id, next);
}

static bool counted_release(uint64_t id) {
    ++releases;
    return vv_atomic_release(id);
}

#define vv_atomic_store counted_store
#define vv_atomic_release counted_release
#include "workers.h"
#undef vv_atomic_release
#undef vv_atomic_store
#undef pthread_create

static void precancelled(void) {
    uint64_t first, second, stopped, n;
    for (unsigned left = 0; left <= 1; ++left) {
        for (unsigned right = 0; right <= 1; ++right) {
            stores = releases = 0;
            assert(vive_precancelled(left, right, &first, &second, &stopped));
            assert(stopped == 1 && releases == 2);
#ifdef REFUSE_LAUNCH
            assert(first == 7 && second == 13 && stores == 1);
#else
            assert(first == (left ? 207 : 107));
            assert(second == (right ? 213 : 113));
            assert(stores == 1 + left + right);
#endif
        }
    }
    /* No claims: nine original jobs, their weighted sum (285), set flag. */
    stores = releases = 0;
    assert(vive_grouped(4, 2, &n) && n == 394);
    assert(stores == 1 && releases == 1);
}

bool may_wait(uint64_t *result) { *result = 7; return true; }

int main(int argc, char **argv) {
    uint64_t n, right;
    if (argc > 1) {
        assert(vive_fork(1, &n, &right) && n == 43 && right == 7);
        return 0;
    }
    /* Poll reason 9, completion 7, free stack, separator, kept stack. */
    assert(vive_flight(0, &n) && n == 97543210);
    assert(vive_flight(2, &n) && n == 97321045);
    assert(vive_flight(3, &n) && n == 97210345);
    assert(vive_flight(4, &n) && n == 97543210);
    assert(vive_fork(0, &n, &right) && n == 43 && right == 5);
    assert(!vive_reserve(UINT64_MAX, &n));
    assert(vive_reserve(0, &n) && n == 0);
    assert(vive_reserve(128, &n) && n == 43);
#ifdef REFUSE_LAUNCH
    assert(vive_contest(&n) && n == 2);
    assert(vive_scatter(&n) && n == 0);
#else
    for (int i = 0; i < 64; ++i) assert(vive_contest(&n) && n == 1);
    assert(vive_scatter(&n) && n == 1725);
#endif
    precancelled();
    assert(vive_grouped(0, 0, &n) && n == 1285);
    assert(vive_grouped(1, 1, &n) && n == 304);
    assert(vive_grouped(4, 0, &n) && n == 285);
    assert(vive_grouped(4, 1, &n) && n == 304);
    const uint8_t weights[] = {1, 0, 0, 3};
    const uint64_t counts[] = {2, 9};
    uint8_t paint[4] = {0};
    assert(!vive_paint_jobs(paint, 4, 5, &n) && !paint[0] && !paint[2]);
    uint8_t marks[4] = {0};
    assert(!vive_split_marks(marks, 4, 5, &n) && !marks[0] && !marks[2]);
#ifdef REFUSE_LAUNCH
    assert(vive_paint_jobs(paint, 4, 2, &n) && n == 4 && !paint[0] && !paint[2]);
    assert(vive_split_marks(marks, 4, 2, &n) && n == 4 && !marks[0] && !marks[2]);
    start_one = true;
    assert(vive_grouped(4, 0, &n) && n == 285 && !start_one);
    n = 99;
    assert(!vive_store(1, 10, &n) && n == 99);
    assert(!vive_sum_point(9, 12, &n) && n == 99);
    assert(!vive_word_pair(counts, 2, &n) && n == 99);
    assert(!vive_weighted_pair(weights, 4, counts, 2, &n) && n == 99);
    assert(vive_snapshot_point(4, &n) && n == 5);
    assert(vive_outcomes(0, 0, &n) && n == 10 - UINT64_C(29));
    assert(vive_cancel(&n) && n == 0);
    assert(vive_pair(1, &n) && n == 1);
    assert(vive_settle(13, &n) && n == 13);
#else
    assert(vive_store(3, 1000, &n) && n == 8000);
    assert(vive_snapshot_point(4, &n) && n == 410);
    assert(vive_paint_jobs(paint, 4, 2, &n) && n == 3 && paint[0] == 1 && paint[2] == 2);
    assert(vive_paint_jobs(paint, 4, 0, &n) && n == 2 && paint[0] == 2);
    assert(vive_paint_jobs(paint, 4, 4, &n) && n == 1 && paint[0] == 1);
    assert(vive_paint_jobs(paint, 0, 0, &n) && n == 0);
    assert(vive_split_marks(marks, 4, 2, &n) && n == 3 && marks[0] == 1 && marks[2] == 2);
    assert(vive_split_marks(marks, 4, 0, &n) && n == 2 && marks[0] == 2);
    assert(vive_outcomes(0, 0, &n) && n == 39);
    assert(vive_outcomes(0, 1, &n) && n == 19);
    assert(vive_outcomes(1, 0, &n) && n == 290);
    assert(vive_outcomes(1, 1, &n) && n == 23);
    assert(vive_sum_byte(255, &n) && n == 512);
    assert(vive_sum_point(9, 12, &n) && n == 42);
    assert(vive_word_pair(counts, 2, &n) && n == 11);
    assert(!vive_word_pair(counts, 1, &n) && n == 11);
    assert(vive_weighted_pair(weights, 4, counts, 2, &n) && n == 539);
    assert(vive_cancel(&n) && n == 8);
    assert(vive_compute(10, &n) && n == 42);
    assert(vive_settle(13, &n) && n == 27);
    assert(vive_pair(1, &n) && n == 20);
    assert(vive_pair(0, &n) && n == 43);
    assert(vive_after_error(2, &n) && n == 13);
    assert(vive_after_error(11, &n) && n == 32);
#endif
}
