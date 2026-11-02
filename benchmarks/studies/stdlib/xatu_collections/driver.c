#define _GNU_SOURCE
#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef __linux__
#include <malloc.h>
#include <unistd.h>
#endif
#ifdef GUEST
#include <valgrind/callgrind.h>
#endif

typedef uint64_t Word;
struct input { Word n, a, b, c, salt; };
struct observed {
    int64_t acquisitions, releases, resizes, requested, live, arena, used, top, brk, minor;
};
#ifdef OBSERVE
extern void allocation_audit_begin(void), allocation_audit_end(void);
extern struct observed observed_state(void);
#endif
static unsigned region, starts, stops;
static bool armed;
static uint64_t start_ns, elapsed;
static struct observed before, after;

static uint64_t clock_ns(clockid_t clock) {
    struct timespec t;
    clock_gettime(clock, &t);
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + t.tv_nsec;
}

static void begin_region(unsigned id) {
    if (!armed || id != region) return;
    ++starts;
#ifdef OBSERVE
    before = observed_state();
    if (getenv("XATU_STRACE")) (void)write(2, "XATU_BEGIN\n", 11);
#elif defined(GUEST)
    CALLGRIND_START_INSTRUMENTATION;
    CALLGRIND_TOGGLE_COLLECT;
#else
    start_ns = clock_ns(CLOCK_MONOTONIC_RAW);
#endif
}

static void end_region(unsigned id) {
    if (!armed || id != region) return;
#ifdef OBSERVE
    if (getenv("XATU_STRACE")) (void)write(2, "XATU_END\n", 9);
    after = observed_state();
#elif defined(GUEST)
    CALLGRIND_TOGGLE_COLLECT;
    CALLGRIND_STOP_INSTRUMENTATION;
#else
    elapsed += clock_ns(CLOCK_MONOTONIC_RAW) - start_ns;
#endif
    ++stops;
}

bool map_phase_mark(Word edge) {
    unsigned id = (unsigned)((edge + 1) / 2);
    if (edge & 1) begin_region(id); else end_region(id);
    return true;
}
bool map_removal_mark(Word edge) { return map_phase_mark(edge); }
bool split_clock_begin(Word mark) { (void)mark; begin_region(1); return true; }
bool split_clock_end(Word mark) { (void)mark; end_region(1); return true; }
void tree_start(void) { begin_region(1); }
void tree_stop(void) { end_region(1); }

#if defined(SERIES)
extern bool ENTRY(Word, Word, Word, Word *);
static bool run(struct input i, Word *out) { return ENTRY(i.n, i.salt, i.a, out); }
#elif defined(PHASES)
#ifdef SHAPED
extern bool ENTRY(Word, Word, Word, Word, Word, Word *);
static bool run(struct input i, Word *out) { return ENTRY(i.n, i.a, i.salt, i.c, i.b, out); }
#else
extern bool ENTRY(Word, Word, Word, Word, Word *);
static bool run(struct input i, Word *out) { return ENTRY(i.n, i.a, i.salt, i.c, out); }
#endif
#elif defined(REMOVAL)
extern bool lookup_prepare(Word, Word), lookup_run(Word, Word, Word *);
static bool run(struct input i, Word *out) { return lookup_run(i.n, i.a, out); }
#elif defined(PACKED)
#ifdef ONLINE
extern bool ENTRY(Word, Word, Word, Word, Word, Word *);
static bool run(struct input i, Word *out) { return ENTRY(i.n, i.a, i.b, i.c, 0, out); }
#elif defined(FLAT)
extern bool ENTRY(Word, Word, Word, Word *);
static bool run(struct input i, Word *out) { return ENTRY(i.n, i.a, i.b, out); }
#else
extern bool ENTRY(Word, Word, Word, Word, Word *);
static bool run(struct input i, Word *out) { return ENTRY(i.n, i.a, i.b, i.c, out); }
#endif
#elif defined(RECORD)
#include "frames.h"
#include "record_layout.h"
extern bool ENTRY(uint8_t *, size_t, Word, Word, Word, Word *);
static bool run(struct input i, Word *out) {
    struct { uint64_t before; xatu_coefficient rows[6]; uint64_t after; } frame;
    _Static_assert(sizeof(frame) == 64, "six FFmpeg coefficient records and two canaries");
    uint8_t *data = (uint8_t *)&frame;
    memset(data, 0x71, sizeof(frame));
    memcpy(data + 8, images[i.a], 48);
    Word comparisons;
    begin_region(1);
    bool ok = ENTRY(data + 8, 48, 0, 6, 8, &comparisons);
    end_region(1);
    for (size_t j = 0; j < 8; ++j)
        if (data[j] != 0x71 || data[56 + j] != 0x71) return false;
    if (!ok || memcmp(data + 8, sorted_images[i.a], 48) != 0) return false;
    *out = 17;
    for (size_t j = 8; j < 56; ++j) *out = *out * 131 + data[j];
    return true;
}
#endif

static Word expected_salt(struct input i, Word expected) {
#if defined(SERIES) || defined(PHASES)
    Word h = 7;
#ifdef PHASES
    Word batch = i.a;
#else
    Word batch = 1;
#endif
    for (Word j = 0; j < batch; ++j) {
        for (Word k = 0; k < i.n; ++k) {
            Word value = i.salt + (j & 255) + k;
#ifdef PHASES
            if (i.b == 1) {
                value = (value ^ (value >> 30)) * UINT64_C(13787848793156543929);
                value = (value ^ (value >> 27)) * UINT64_C(10723151780598845931);
                value ^= value >> 31;
            } else if (i.b == 2) value <<= 8;
#endif
            h = h * 33 + (value ^ 90);
        }
    }
    return h;
#else
    (void)i;
    return expected;
#endif
}

int main(int argc, char **argv) {
    if (argc != 9) return 1;
    struct input i = { strtoull(argv[1], 0, 0), strtoull(argv[2], 0, 0),
                       strtoull(argv[3], 0, 0), strtoull(argv[4], 0, 0), strtoull(argv[5], 0, 0) };
    region = (unsigned)strtoul(argv[6], 0, 0);
    Word repeats = strtoull(argv[7], 0, 0), expected = strtoull(argv[8], 0, 0), out = 0;
#ifdef __linux__
    if (getenv("XATU_NO_TRIM") && !mallopt(M_TRIM_THRESHOLD, -1)) return 2;
#endif
#ifdef REMOVAL
    if (!lookup_prepare(i.n, i.a)) return 3;
#endif
#ifdef RECORD
    xatu_coefficient refusal_rows[6];
    uint8_t *refusal_frame = (uint8_t *)refusal_rows;
    memcpy(refusal_frame, images[i.a], sizeof(refusal_rows));
    Word scratch = 0;
    if (ENTRY(refusal_frame, 48, 0, 7, 8, &scratch) || memcmp(refusal_frame, images[i.a], 48)) return 7;
    if (!ENTRY(refusal_frame, 48, 48, 0, 8, &scratch) || memcmp(refusal_frame, images[i.a], 48)) return 8;
#endif
    /* The independently calculated digest and full record frames precede all measurements. */
    if (!run(i, &out) || out != expected) {
        fprintf(stderr, "wrong output, got %" PRIu64 " expected %" PRIu64 "\n", out, expected);
        return 4;
    }
    Word cycle[256], cycle_count = repeats < 256 ? repeats : 256;
    for (Word k = 0; k < cycle_count; ++k) {
        struct input sample = i;
#if defined(SERIES) || defined(PHASES)
        sample.salt += k;
#endif
        cycle[k] = expected_salt(sample, expected);
    }
    armed = true;
    Word run_wall_start = clock_ns(CLOCK_MONOTONIC_RAW), run_cpu_start = clock_ns(CLOCK_THREAD_CPUTIME_ID);
#if !defined(OBSERVE) && !defined(GUEST)
    if (region == 0 && repeats) {
        Word checksum = 0;
        uint64_t start = clock_ns(CLOCK_MONOTONIC_RAW);
        for (Word k = 0; k < repeats; ++k) {
            struct input sample = i;
#if defined(SERIES) || defined(PHASES)
            sample.salt += k & 255;
#endif
            if (!run(sample, &out)) return 5;
            checksum += out;
        }
        elapsed = clock_ns(CLOCK_MONOTONIC_RAW) - start;
        Word expected_sum = 0;
        for (Word k = 0; k < repeats; ++k) expected_sum += cycle[k & 255];
        if (checksum != expected_sum) return 5;
        starts = stops = (unsigned)repeats;
    } else
#endif
    for (Word k = 0; k < repeats; ++k) {
#ifdef OBSERVE
        allocation_audit_begin();
#endif
        begin_region(0);
        struct input sample = i;
#if defined(SERIES) || defined(PHASES)
        sample.salt += k & 255;
#endif
        bool ok = run(sample, &out);
        end_region(0);
#ifdef OBSERVE
        allocation_audit_end();
#endif
        if (!ok || out != cycle[k & 255]) return 5;
    }
    if (starts != repeats || stops != repeats) return 6;
    Word run_cpu = clock_ns(CLOCK_THREAD_CPUTIME_ID) - run_cpu_start;
    Word run_wall = clock_ns(CLOCK_MONOTONIC_RAW) - run_wall_start;
    printf("%" PRIu64 " %" PRIu64 " %u %" PRIu64 " %" PRIu64, expected, elapsed, stops, run_wall, run_cpu);
#ifdef OBSERVE
#define DELTA(field) (after.field - before.field)
    printf(" %" PRId64 " %" PRId64 " %" PRId64 " %" PRId64 " %" PRId64
           " %" PRId64 " %" PRId64 " %" PRId64 " %" PRId64 " %" PRId64,
           DELTA(acquisitions), DELTA(releases), DELTA(resizes), DELTA(requested), DELTA(live),
           DELTA(arena), DELTA(used), DELTA(top), DELTA(brk), DELTA(minor));
#endif
    putchar('\n');
    return 0;
}
