#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

typedef struct {
    uint8_t tag;
    uint64_t first, second;
} ScalarRow;

#ifdef EAGER
#define TABLE flat_eager
#else
#define TABLE flat_conditional
#endif

bool TABLE(uint64_t n, uint64_t x, uint64_t mode, uint64_t *result) {
    if (n > PTRDIFF_MAX / sizeof(ScalarRow)) return false;
    ScalarRow *rows = n ? malloc(n * sizeof(*rows)) : NULL;
    if (n && !rows) return false;
    for (uint64_t i = 0; i < n; ++i) {
        x = x * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
        uint64_t arm = mode == 0 ? 0 : mode == 1 ? i & 1 : x >> 63;
        rows[i].tag = (uint8_t)arm;
        rows[i].first = x;
#ifdef EAGER
        rows[i].second = x ^ i;
#else
        if (arm) rows[i].second = x ^ i;
#endif
    }
    uint64_t digest = UINT64_C(14695981039346656037);
    while (n) {
        const ScalarRow *row = &rows[--n];
        uint64_t value = row->first;
        if (row->tag) value += row->second * 3;
        digest = (digest ^ value) * UINT64_C(1099511628211);
    }
    free(rows);
    *result = digest;
    return true;
}

