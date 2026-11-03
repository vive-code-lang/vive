/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <time.h>

static uint64_t started, elapsed, comparisons, swaps, previous, residents;

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

bool order_phase(uint64_t phase) {
    if (phase == 1) started = now();
    if (phase == 2) elapsed += now() - started;
    return true;
}

bool observe_compare(uint64_t count) { comparisons += count; return true; }
bool observe_swap(uint64_t count) { swaps += count; return true; }
bool observe_reverse(uint64_t length) { swaps += length / 2; return true; }

static uint64_t key(uint64_t x) {
    for (unsigned i = 0; i < 4; ++i) {
        x = (x ^ (x >> 30)) * UINT64_C(13787848793156543929);
        x = (x ^ (x >> 27)) * UINT64_C(10723151780598845931);
        x ^= x >> 31;
    }
    return x;
}

bool order_projected(uint64_t a, uint64_t b, uint64_t *order) {
    uint64_t x = key(a), y = key(b);
    *order = x < y ? 0 : x == y ? 1 : 2;
    return true;
}

/* Runs outside the clock. The sum and xor of unique payload IDs alone
   would miss duplicates, so keep the exact identity set for these sizes. */
static unsigned char seen[1024];
bool observe_resident(uint64_t id, uint64_t rank) {
    assert(id && id <= sizeof seen && !seen[id-1] && rank <= previous);
    seen[id-1] = 1;
    previous = rank;
    ++residents;
    return true;
}

#ifdef RESIDENT
extern bool vive_order_entry(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
#else
extern bool vive_order_entry(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
#endif

void order_sample(uint64_t n, uint64_t shape, uint64_t reps, uint64_t *out) {
    uint64_t digest = 0;
    elapsed = comparisons = swaps = 0;
    for (uint64_t i = 0; i < reps; ++i) {
#ifdef RESIDENT
        assert(n <= sizeof seen);
        for (uint64_t j = 0; j < n; ++j) seen[j] = 0;
        previous = UINT64_MAX;
        residents = 0;
        assert(vive_order_entry(n, 0, 1, shape, 0, UINT64_MAX, &digest));
        assert(residents == n);
#else
        assert(vive_order_entry(n, 0, 1, shape, &digest));
#endif
    }
    out[0] = digest;
    out[1] = elapsed;
    out[2] = comparisons;
    out[3] = swaps;
}
