#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>

extern int __real_sort_offsets(const void *, const void *);
static uint64_t calls;

int __wrap_sort_offsets(const void *left, const void *right) {
    ++calls;
    return __real_sort_offsets(left, right);
}

__attribute__((destructor)) static void report_calls(void) {
    fprintf(stderr, "comparisons=%" PRIu64 "\n", calls);
}
