#include <stddef.h>
#include <stdio.h>

void *__real_malloc(size_t bytes);
void __real_free(void *ptr);

static size_t mallocs, frees;

void *__wrap_malloc(size_t bytes) {
    ++mallocs;
    return __real_malloc(bytes);
}

void __wrap_free(void *ptr) {
    if (ptr) ++frees;
    __real_free(ptr);
}

__attribute__((destructor)) static void report_allocations(void) {
    fprintf(stderr, "%zu %zu\n", mallocs, frees);
}
