// All three implementations use this clock around the selected operation.
#include "bench_clock.h"
#include <stdbool.h>
#include <stdint.h>
static struct timespec begin;
static uint64_t elapsed;

bool slice_clock_begin(uint64_t mark) {
    (void)mark;
    return bench_clock_read(&begin) == 0;
}
bool slice_clock_end(uint64_t mark) {
    (void)mark;
    struct timespec end;
    if (bench_clock_read(&end)) return false;
    elapsed += UINT64_C(1000000000) * (end.tv_sec - begin.tv_sec) + end.tv_nsec - begin.tv_nsec;
    return true;
}
bool slice_clock_elapsed(uint64_t reset, uint64_t *ticks) {
    *ticks = elapsed;
    if (reset) elapsed = 0;
    return true;
}
bool sort_clock_begin(uint64_t cut) { return slice_clock_begin(cut); }
bool sort_clock_end(uint64_t cut) { return slice_clock_end(cut); }
bool copy_clock_start(uint64_t first) { return slice_clock_begin(first); }
bool copy_clock_stop(uint64_t first) { return slice_clock_end(first); }
bool rotation_meter(uint64_t active) {
    return active ? slice_clock_begin(active) : slice_clock_end(active);
}
void join_start(void) { slice_clock_begin(0); }
void join_stop(void) { slice_clock_end(0); }
bool reverse_start(uint64_t mark) { return slice_clock_begin(mark); }
bool reverse_stop(uint64_t mark) { return slice_clock_end(mark); }
