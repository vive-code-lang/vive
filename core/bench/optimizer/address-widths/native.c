#include "vive_core.h"
#include <inttypes.h>
#include <stdio.h>

int main(void) {
    uint64_t p, n, q, m;
    printf("%zu %zu\n", sizeof(uintptr_t) * CHAR_BIT, _Alignof(uint64_t));
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64, &p, &n, &q, &m) == 4) {
        vv_addr_range a, b;
        bool first = vv_addr_range_open(&a, (const void *)(uintptr_t)p, (size_t)n);
        bool second = vv_addr_range_open(&b, (const void *)(uintptr_t)q, (size_t)m);
        size_t bytes = 0;
        bool word = vv_rt_word_span_size((const uint64_t *)(uintptr_t)p, (size_t)n, &bytes);
        printf("%d %d %" PRIuPTR " %" PRIuPTR " %" PRIuPTR " %" PRIuPTR " %d %d %zu\n",
               first, second, a.first, a.last, b.first, b.last,
               first && second && vv_addr_ranges_overlap(a, b), word, bytes);
    }
    return ferror(stdin) != 0;
}
