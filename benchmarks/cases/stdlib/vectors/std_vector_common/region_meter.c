#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <time.h>
#ifdef REGION_INSTRUCTIONS
#include <valgrind/callgrind.h>
#endif

static uint64_t started, elapsed, opened, closed;
static volatile uint64_t text_observed;

#if !defined(REGION_CHECK) && !defined(REGION_INSTRUCTIONS)
static uint64_t now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}
#endif

static void start(void) {
    ++opened;
#if defined(REGION_INSTRUCTIONS) && !defined(REGION_SYMBOL)
    CALLGRIND_START_INSTRUMENTATION;
#elif !defined(REGION_CHECK) && !defined(REGION_INSTRUCTIONS)
    started = now();
#endif
}

static void stop(void) {
#if defined(REGION_INSTRUCTIONS) && !defined(REGION_SYMBOL)
    CALLGRIND_STOP_INSTRUMENTATION;
#elif !defined(REGION_CHECK) && !defined(REGION_INSTRUCTIONS)
    elapsed += now() - started;
#endif
    ++closed;
}

bool rotation_meter(uint64_t active) {
    if (active) start(); else stop();
    return true;
}
bool splice_mark(uint64_t active) { return rotation_meter(active); }
bool text_meter(uint64_t active, uint64_t result) {
    if (active) start();
    else {
        text_observed = result;
        stop();
    }
    return true;
}
bool vive_region_begin(uint64_t tag) { (void)tag; start(); return true; }
bool vive_region_end(uint64_t tag) { (void)tag; stop(); return true; }
bool clone_clock_start(uint64_t tag) { return vive_region_begin(tag); }
bool clone_clock_stop(uint64_t tag) { return vive_region_end(tag); }
void within_start(void) { start(); }
void within_stop(void) { stop(); }
void resize_clock_start(void) { start(); }
void resize_clock_stop(void) { stop(); }

__attribute__((destructor)) static void report_region(void) {
    fprintf(stderr, "vector-region %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
            opened, closed, elapsed);
}
