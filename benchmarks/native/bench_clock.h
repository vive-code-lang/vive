// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once

// Include before system headers so Darwin exposes its high-resolution clock.
#define _POSIX_C_SOURCE 200809L
#ifdef __APPLE__
#define _DARWIN_C_SOURCE
#endif
#include <time.h>

static inline int bench_clock_read(struct timespec *sample) {
#ifdef __APPLE__
    return clock_gettime(CLOCK_MONOTONIC_RAW, sample);
#else
    return clock_gettime(CLOCK_MONOTONIC, sample);
#endif
}
