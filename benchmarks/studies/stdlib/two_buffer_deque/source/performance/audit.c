#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern bool KERNEL(uint64_t, uint64_t, uint64_t *);
static bool active;
static uint64_t allocations, releases, resizes, bytes_requested, live_bytes, peak_bytes;
static uint64_t pop_start, cleanup_start, pop_attempts, cleanup_live;
static uint64_t initial_a, initial_b, peak_a, peak_b, close_a, close_b;
static uint64_t *drops, drop_count, drop_capacity;
void perf_alloc(uint64_t bytes) {
    if (!active) return;
    ++allocations; bytes_requested += bytes; live_bytes += bytes;
    if (peak_bytes < live_bytes) peak_bytes = live_bytes;
}
void perf_free(uint64_t bytes) {
    if (!active) return;
    assert(bytes <= live_bytes);
    ++releases; live_bytes -= bytes;
}
void perf_resize(uint64_t old, uint64_t next) {
    if (!active) return;
    assert(old <= live_bytes);
    ++resizes; bytes_requested += next; live_bytes = live_bytes - old + next;
    if (peak_bytes < live_bytes) peak_bytes = live_bytes;
}
void perf_drop(uint64_t value) {
    if (!active) return;
    assert(drop_count < drop_capacity);
    drops[drop_count++] = value;
}
void perf_state(uint64_t phase, uint64_t ca, uint64_t cb, uint64_t a, uint64_t b) {
    if (!active) return;
    if (ca != UINT64_MAX) { assert(a <= ca && b <= cb); }
#ifdef ARM_TWO
    uint64_t half = ((a + b) >> 1) + ((a + b) & 1);
    assert(half <= ca && half <= cb);
#endif
    if (phase == 0) { initial_a = ca; initial_b = cb; }
    if (ca > peak_a) peak_a = ca;
    if (cb > peak_b) peak_b = cb;
    if (phase == 3) { pop_start = allocations + resizes; ++pop_attempts; }
    if (phase == 4) assert(pop_start == allocations + resizes);
    if (phase == 5) {
        cleanup_start = allocations + resizes; cleanup_live = a + b;
        close_a = ca; close_b = cb;
    }
    if (phase == 6) { assert(cleanup_start == allocations + resizes); assert(a + b == 0); }
}
int main(int argc, char **argv) {
    if (argc != 3) return 2;
    uint64_t n = strtoull(argv[1], 0, 10), mode = strtoull(argv[2], 0, 10), result = 0;
    if (mode > 5 || n > 65536) return 2;
    drop_capacity = n;
    drops = malloc((n + 1) * sizeof *drops);
    assert(drops);
    active = true;
    bool ok = KERNEL(n, mode, &result);
    active = false;
    assert(ok && live_bytes == 0 && allocations == releases);
    printf("{\"digest\":%" PRIu64 ",\"allocations\":%" PRIu64 ",\"frees\":%" PRIu64
           ",\"resizes\":%" PRIu64 ",\"requested_bytes\":%" PRIu64 ",\"peak_live_bytes\":%" PRIu64
           ",\"initial_caps\":[%" PRIu64 ",%" PRIu64 "],\"peak_caps\":[%" PRIu64 ",%" PRIu64
           "],\"close_caps\":[%" PRIu64 ",%" PRIu64 "],\"live_at_close\":%" PRIu64
           ",\"zero_alloc_pop_attempts\":%" PRIu64 ",\"drops\":[",
           result, allocations, releases, resizes, bytes_requested, peak_bytes,
           initial_a, initial_b, peak_a, peak_b, close_a, close_b, cleanup_live, pop_attempts);
    for (uint64_t i = 0; i < drop_count; ++i) printf("%s%" PRIu64, i ? "," : "", drops[i]);
    puts("]}");
    free(drops);
}
