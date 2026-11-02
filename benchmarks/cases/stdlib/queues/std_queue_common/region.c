#define _POSIX_C_SOURCE 200809L
#include <stdbool.h>
#include <stdint.h>
#include <time.h>

static uint64_t start_ns, elapsed_ns;
static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000u + t.tv_nsec;
}
bool queue_mark(uint64_t active) {
    if (active) start_ns = now();
    else elapsed_ns = now() - start_ns;
    return true;
}
uint64_t queue_clock_ns(void) { return elapsed_ns; }
bool rotation_meter(uint64_t active) { return queue_mark(active); }
bool deque_mark(uint64_t active) { return queue_mark(active); }
bool text_meter(uint64_t active, uint64_t sample) { (void)sample; return queue_mark(active); }
void list_start(void) { queue_mark(1); }
void list_stop(void) { queue_mark(0); }
void ring_start(void) { queue_mark(1); }
void ring_stop(void) { queue_mark(0); }
