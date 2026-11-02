#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <time.h>
uint64_t elapsed,markers;
static uint64_t begin;
#ifndef CONTROL
static uint64_t now(void) { struct timespec ts; assert(!clock_gettime(CLOCK_MONOTONIC_RAW,&ts)); return (uint64_t)ts.tv_sec*1000000000+ts.tv_nsec; }
#endif
bool text_meter(uint64_t active,uint64_t value) {
    (void)value;
#ifdef CONTROL
    if (!active) ++markers;
#else
    if (active) begin=now();
    else {elapsed+=now()-begin; ++markers;}
#endif
    return true;
}
