/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <time.h>
#ifdef AUDIT
#include <pthread.h>
#include <stdlib.h>
#endif

typedef bool pair(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
extern pair vive_serial, vive_joined;

#ifdef AUDIT
/* Only the untimed binary redirects the emitted pthread calls. Check the
   thread that actually entered the callback is the one the caller joined. */
static unsigned creates, starts, joins;
static pthread_t caller, launched;
static void *(*body)(void *);
static void *start(void *arg) {
    if (pthread_equal(pthread_self(), caller)) abort();
    ++starts;
    return body(arg);
}
int observe_create(pthread_t *t, const pthread_attr_t *a, void *(*fn)(void *), void *arg) {
    body = fn;
    caller = pthread_self();
    int status = pthread_create(t, a, start, arg);
    if (status == 0) {
        launched = *t;
        ++creates;
    }
    return status;
}
int observe_join(pthread_t t, void **result) {
    if (!pthread_equal(t, launched)) abort();
    int status = pthread_join(t, result);
    if (status == 0) ++joins;
    return status;
}
#endif

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

int main(void) {
    uint64_t nl, nr, ls, rs, reps;
    unsigned mode;
    while (scanf("%u %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64,
                 &mode, &nl, &nr, &ls, &rs, &reps) == 6) {
        pair *run = mode ? vive_joined : vive_serial;
        uint64_t left = 0, right = 0, sum = 0;
#ifdef AUDIT
        starts = creates = joins = 0;
#endif
        uint64_t before = now();
        for (uint64_t i = 0; i < reps; ++i) {
            if (!run(nl, ls + (i & 3), nr, rs - (i & 3), &left, &right)) return 2;
            sum += 31 * left + right;
        }
        uint64_t elapsed = now() - before;
        printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64, elapsed, sum, left, right);
#ifdef AUDIT
        printf(" %u %u %u", creates, starts, joins);
#endif
        puts("");
        fflush(stdout);
    }
    return ferror(stdin) ? 3 : 0;
}
