// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Linux probe for the 496-word scattered suffix. Link the stock Vive object.
#define _GNU_SOURCE
#include <fcntl.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

extern bool vive_bench_std_slice_cached_words(uint64_t n, uint64_t cut,
                                             uint64_t reverse, uint64_t shape,
                                             uint64_t *result);
enum { region_bytes = 1 << 20, radix_scratch_bytes = 9984 };
static uint8_t *arena;
static size_t used, spacing, allocations, sizes[3];
static bool trace;
static unsigned samples, calls;
static uint64_t began, elapsed;

static uint64_t now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return UINT64_C(1000000000) * ts.tv_sec + ts.tv_nsec;
}

bool slice_clock_begin(uint64_t mark) {
    (void)mark;
    began = now();
    return true;
}

bool slice_clock_end(uint64_t mark) {
    (void)mark;
    elapsed += now() - began;
    return true;
}

bool slice_clock_elapsed(uint64_t reset, uint64_t *result) {
    *result = elapsed;
    if (reset) elapsed = 0;
    return true;
}

void *__wrap_malloc(size_t size) {
    if (size == radix_scratch_bytes) used += spacing;
    used = (used + 15) & ~(size_t)15;
    size_t *header = (size_t *)(arena + used);
    header[0] = size;
    used += 16 + size;
    if (trace) {
        if (allocations < 3) sizes[allocations] = size;
        ++allocations;
    }
    return (uint8_t *)header + 16;
}

void *__wrap_calloc(size_t count, size_t width) {
    size_t size = count * width;
    void *result = __wrap_malloc(size);
    memset(result, 0, size);
    return result;
}

void *__wrap_realloc(void *old, size_t size) {
    void *result = __wrap_malloc(size);
    if (old) {
        size_t previous = ((size_t *)old)[-2];
        memcpy(result, old, previous < size ? previous : size);
    }
    return result;
}

void __wrap_free(void *ignored) { (void)ignored; }

static void run_case(void) {
    used = 0;
    uint64_t result;
    if (!vive_bench_std_slice_cached_words(512, 16, 0, 3, &result) ||
        result != UINT64_C(14386567916910654791)) {
        fputs("scattered suffix digest mismatch\n", stderr);
        exit(1);
    }
}

static void *measure(void *unused) {
    (void)unused;
    uint8_t stack_anchor;
    trace = true;
    run_case();
    trace = false;
    if (allocations != 3 || sizes[0] != 4096 || sizes[1] != 7936 ||
        sizes[2] != radix_scratch_bytes) {
        fputs("cached word allocation pattern changed\n", stderr);
        exit(1);
    }
    for (unsigned i = 0; i < 64; ++i) run_case();
    printf("%" PRIxPTR " %" PRIxPTR " %" PRIxPTR,
           (uintptr_t)&vive_bench_std_slice_cached_words, (uintptr_t)arena,
           (uintptr_t)&stack_anchor);
    for (unsigned sample = 0; sample < samples; ++sample) {
        elapsed = 0;
        for (unsigned i = 0; i < calls; ++i) run_case();
        printf(" %.1f", (double)elapsed / calls);
    }
    putchar('\n');
    return NULL;
}

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    int fd = open(argv[1], O_RDWR);
    spacing = strtoull(argv[2], NULL, 10);
    samples = (unsigned)strtoul(argv[3], NULL, 10);
    calls = (unsigned)strtoul(argv[4], NULL, 10);
    int flags = MAP_SHARED | MAP_FIXED_NOREPLACE;
    int protection = PROT_READ | PROT_WRITE;
    arena = mmap((void *)UINT64_C(0x6300000000), region_bytes, protection, flags, fd, 0);
    void *stack = mmap((void *)UINT64_C(0x7200000000), region_bytes + 65536,
                       protection, flags, fd, region_bytes);
    if (arena == MAP_FAILED || stack == MAP_FAILED) {
        perror("map shared placement");
        return 1;
    }
    close(fd);
    pthread_t thread;
    pthread_attr_t attr;
    pthread_attr_init(&attr);
    if (pthread_attr_setstack(&attr, stack, region_bytes) ||
        pthread_create(&thread, &attr, measure, NULL)) return 1;
    pthread_attr_destroy(&attr);
    return pthread_join(thread, NULL);
}
