#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static unsigned deny_at, attempts;

void *__real_malloc(size_t);
void *__real_calloc(size_t, size_t);
void *__real_realloc(void *, size_t);

/* LTO may implement growth from an empty owner with malloc. Fail a logical
   request by order so each legal choice of libc entry exercises the same edge. */
void *__wrap_malloc(size_t size) {
    return ++attempts == deny_at ? NULL : __real_malloc(size);
}

void *__wrap_calloc(size_t n, size_t size) {
    return ++attempts == deny_at ? NULL : __real_calloc(n, size);
}

void *__wrap_realloc(void *ptr, size_t size) {
    return ++attempts == deny_at ? NULL : __real_realloc(ptr, size);
}

bool vive_allocation_edges(const uint64_t *, size_t, uint64_t *);

int main(void) {
    const uint64_t expected[] = {7, 9, 11};
    int failed = 0;
    for (deny_at = 0; deny_at <= 2; ++deny_at) {
        uint64_t result = 0;
        attempts = 0;
        if (!vive_allocation_edges(NULL, 0, &result) || result != expected[deny_at] ||
            attempts != (deny_at == 1 ? 1u : 2u)) {
            fprintf(stderr, "denial %u returned %llu after %u attempts\n",
                    deny_at, (unsigned long long)result, attempts);
            failed = 1;
        }
    }
    return failed;
}
