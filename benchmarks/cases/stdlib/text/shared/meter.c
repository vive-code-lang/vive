// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench_clock.h"
#include <stdbool.h>
#include <stdint.h>

#ifdef __linux__
extern void vive_text_observe(unsigned phase) __attribute__((weak));
#else
static void (*const vive_text_observe)(unsigned) = 0;
#endif
static struct timespec started;
static uint64_t elapsed;
static bool measuring;

bool vive_text_mark(uint64_t phase, uint64_t tag) {
    (void)tag;
    if (phase == 1) {
        if (bench_clock_read(&started)) return false;
        if (measuring && vive_text_observe) vive_text_observe(1);
    } else {
        if (measuring && vive_text_observe) vive_text_observe(2);
        struct timespec ended;
        if (bench_clock_read(&ended)) return false;
        elapsed += UINT64_C(1000000000) * (ended.tv_sec - started.tv_sec) + ended.tv_nsec - started.tv_nsec;
    }
    return true;
}

bool vive_text_elapsed(uint64_t mode, uint64_t *ticks) {
    measuring = mode == UINT64_MAX - 1;
    if (measuring) elapsed = 0;
    *ticks = elapsed;
    return true;
}

bool text_meter(uint64_t active, uint64_t sample) {
    return vive_text_mark(active ? 1 : 2, sample);
}
