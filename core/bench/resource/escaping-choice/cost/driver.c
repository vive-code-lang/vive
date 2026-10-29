#define _GNU_SOURCE
#include <inttypes.h>
#include <sched.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

typedef bool (*program)(uint64_t, uint64_t, uint64_t, uint64_t *);
extern bool vive_public_table(uint64_t, uint64_t, uint64_t, uint64_t *);
extern bool inline_table(uint64_t, uint64_t, uint64_t, uint64_t *);
extern bool rust_table(uint64_t, uint64_t, uint64_t, uint64_t *);
extern bool cpp_table(uint64_t, uint64_t, uint64_t, uint64_t *);
extern size_t rust_layout(void), cpp_layout(void);
#ifdef FLAT_CONTROL
extern bool flat_conditional(uint64_t, uint64_t, uint64_t, uint64_t *);
extern bool flat_eager(uint64_t, uint64_t, uint64_t, uint64_t *);
static program programs[] = {inline_table, flat_conditional, flat_eager, rust_table};
#else
static program programs[] = {vive_public_table, inline_table, rust_table, cpp_table};
#endif

#ifdef ALLOCATION_AUDIT
#include <stdlib.h>
static bool active;
static int deny;
static uint64_t attempts, acquired, frees, requested;
extern void *__real_malloc(size_t), *__real_calloc(size_t, size_t), *__real_realloc(void *, size_t);
extern void __real_free(void *);

static bool refused(size_t n) {
    if (!active || !n) return false;
    requested += n;
    return attempts++ == (uint64_t)deny;
}
void *__wrap_malloc(size_t n) {
    if (refused(n)) return NULL;
    void *p = __real_malloc(n);
    acquired += active && p != NULL;
    return p;
}
void *__wrap_calloc(size_t n, size_t size) {
    if (refused(n * size)) return NULL;
    void *p = __real_calloc(n, size);
    acquired += active && p != NULL;
    return p;
}
void *__wrap_realloc(void *old, size_t n) {
    if (refused(n)) return NULL;
    void *p = __real_realloc(old, n);
    acquired += active && !old && p != NULL;
    return p;
}
void __wrap_free(void *p) {
    frees += active && p != NULL;
    __real_free(p);
}
#else
static uint64_t now(clockid_t clock) {
    struct timespec t;
    clock_gettime(clock, &t);
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + t.tv_nsec;
}
#endif

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "layout")) {
        printf("%zu %zu\n", rust_layout(), cpp_layout());
        return 0;
    }
    unsigned which, repeats;
    uint64_t n, seed, mode;
    int denial;
    while (scanf("%u %" SCNu64 " %" SCNu64 " %" SCNu64 " %u %d",
                 &which, &n, &seed, &mode, &repeats, &denial) == 6) {
        uint64_t result = UINT64_C(413);
        program call = programs[which];
#ifdef ALLOCATION_AUDIT
        attempts = acquired = frees = requested = 0;
        deny = denial;
        active = true;
        bool ok = call(n, seed, mode, &result);
        active = false;
        printf("%u %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
               ok, result, attempts, acquired, frees, requested);
#else
        if (!call(n, seed, mode, &result)) return 1;
        int cpu = sched_getcpu();
        uint64_t t0 = now(CLOCK_MONOTONIC_RAW), c0 = now(CLOCK_THREAD_CPUTIME_ID);
        for (unsigned rep = 0; rep < repeats; ++rep)
            if (!call(n, seed, mode, &result)) return 1;
        uint64_t c1 = now(CLOCK_THREAD_CPUTIME_ID), t1 = now(CLOCK_MONOTONIC_RAW);
        printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " %d %d\n",
               result, t1 - t0, c1 - c0, cpu, sched_getcpu());
#endif
    }
    return ferror(stdin) != 0;
}

