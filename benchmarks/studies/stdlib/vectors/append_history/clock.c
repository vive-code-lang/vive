#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <time.h>

uint64_t append_elapsed;
#ifndef APPEND_CONTROL
static uint64_t start;
static uint64_t now(void) {
    struct timespec t;
    assert(clock_gettime(CLOCK_MONOTONIC_RAW,&t)==0);
    return (uint64_t)t.tv_sec*UINT64_C(1000000000)+(uint64_t)t.tv_nsec;
}
#endif
bool text_meter(uint64_t active,uint64_t sample) {
    (void)sample;
#ifdef APPEND_CONTROL
    if (!active) ++append_elapsed;
#else
    if (active) start=now();
    else append_elapsed+=now()-start;
#endif
    return true;
}
