// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef struct {
    const uint8_t *left, *right;
    size_t left_size, right_size;
} pair;

extern bool vive_order(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);

uint64_t key_batch(const pair *pairs, size_t count, unsigned repetitions) {
    uint64_t sum = 0;
    for (unsigned rep = 0; rep < repetitions; ++rep) {
        for (size_t i = 0; i < count; ++i) {
            uint64_t order;
            const pair *p = &pairs[i];
            if (!vive_order(p->left, p->left_size, p->right, p->right_size, &order))
                return UINT64_MAX;
            sum += order;
        }
    }
    return sum;
}
