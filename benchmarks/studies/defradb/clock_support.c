// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <stdint.h>
#include <time.h>
#ifdef DEFRA_CALLGRIND
#include <valgrind/callgrind.h>
#endif
uint64_t defra_cpu_ns(void) {
    struct timespec t;
    assert(clock_gettime(CLOCK_PROCESS_CPUTIME_ID,&t)==0);
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
void defra_collect_begin(void) {
#ifdef DEFRA_CALLGRIND
    CALLGRIND_ZERO_STATS;
    CALLGRIND_TOGGLE_COLLECT;
#endif
}
void defra_collect_end(void) {
#ifdef DEFRA_CALLGRIND
    CALLGRIND_TOGGLE_COLLECT;
#endif
}
