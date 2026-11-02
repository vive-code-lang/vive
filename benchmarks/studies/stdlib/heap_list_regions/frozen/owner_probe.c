/* Observe ordinary two-word payload allocations and their actual releases.
 * This observer is linked only into the untimed ownership programs. */
#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#define CAPACITY 4096
static bool active;
static struct { void *ptr; unsigned id; } live[CAPACITY];
static struct { unsigned id; uint64_t head; } dropped[CAPACITY];
static unsigned nlive, ndropped, allocated, released;
static unsigned first, last, allocated_begin, allocated_end, released_begin, released_end;

static void *record(void *ptr, size_t size) {
    if (active && ptr) {
        ++allocated;
        if (size == 2 * sizeof(uint64_t)) {
            assert(nlive < CAPACITY);
            live[nlive].ptr = ptr;
            live[nlive++].id = allocated;
        }
    }
    return ptr;
}

static void forget(void *ptr) {
    if (!active || !ptr) return;
    ++released;
    for (unsigned i = 0; i < nlive; ++i) {
        if (live[i].ptr != ptr) continue;
        uint64_t words[2];
        memcpy(words, ptr, sizeof(words));
        if (words[1] == (words[0] ^ 90)) {
            assert(ndropped < CAPACITY);
            dropped[ndropped].id = live[i].id;
            dropped[ndropped++].head = words[0];
        }
        live[i] = live[--nlive];
        break;
    }
}

extern void *__real_malloc(size_t), *__real_calloc(size_t, size_t), *__real_realloc(void *, size_t);
extern void __real_free(void *);
void *__wrap_malloc(size_t n) { return record(__real_malloc(n), n); }
void *__wrap_calloc(size_t n, size_t s) { return record(__real_calloc(n, s), n * s); }
void *__wrap_realloc(void *p, size_t n) { forget(p); return record(__real_realloc(p, n), n); }
void __wrap_free(void *p) { forget(p); __real_free(p); }
#ifdef WRAP_CXX_ALLOC
extern void *__real__Znwm(size_t);
extern void __real__ZdlPv(void *), __real__ZdlPvm(void *, size_t);
void *__wrap__Znwm(size_t n) { return record(__real__Znwm(n), n); }
void __wrap__ZdlPv(void *p) { forget(p); __real__ZdlPv(p); }
void __wrap__ZdlPvm(void *p, size_t n) { forget(p); __real__ZdlPvm(p, n); }
#endif

void owner_begin(void) {
    nlive = ndropped = allocated = released = first = last = 0;
    active = true;
}
bool queue_mark(uint64_t start) {
    if (start) {
        first = ndropped; allocated_begin = allocated; released_begin = released;
    } else {
        last = ndropped; allocated_end = allocated; released_end = released;
    }
    return true;
}
bool text_meter(uint64_t start, uint64_t sample) {
    (void)sample;
    return queue_mark(start);
}
void owner_print(void) {
    active = false;
    assert(nlive == 0);
    printf("%u %u %u %u %u %u", first, last, allocated, released,
           allocated_end - allocated_begin, released_end - released_begin);
    for (unsigned i = 0; i < ndropped; ++i)
        printf(" %u,%" PRIu64, dropped[i].id, dropped[i].head);
    putchar('\t');
}
