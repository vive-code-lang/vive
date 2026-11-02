// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

// Both language controls cross this allocation boundary just as the owner export does.
uint64_t *db_ordering_copy(const uint64_t *source, size_t count) {
    if (!source || count < 2 || count > SIZE_MAX / sizeof *source) return NULL;
    uint64_t *copy = malloc(count * sizeof *copy);
    if (copy) memcpy(copy, source, count * sizeof *copy);
    return copy;
}
