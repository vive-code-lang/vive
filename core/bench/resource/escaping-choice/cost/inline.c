#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

typedef struct { uint64_t value; } One;
typedef struct { uint64_t a, b; } Two;
#include "row.h"

bool inline_table(uint64_t n, uint64_t x, uint64_t mode, uint64_t *result) {
    if (n > PTRDIFF_MAX / sizeof(Row)) return false;
    Row *rows = n ? malloc(n * sizeof(*rows)) : NULL;
    if (n && !rows) return false;
    for (uint64_t i = 0; i < n; ++i) {
        x = x * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
        uint64_t arm = mode == 0 ? 0 : mode == 1 ? i & 1 : x >> 63;
        rows[i] = arm ? Row_right((Two){x, x ^ i}) : Row_left((One){x});
    }
    uint64_t digest = UINT64_C(14695981039346656037);
    while (n) {
        One one;
        Two two;
        uint64_t value = Row_take(rows[--n], &one, &two) == 0 ? one.value : two.a + two.b * 3;
        digest = (digest ^ value) * UINT64_C(1099511628211);
    }
    free(rows);
    *result = digest;
    return true;
}

