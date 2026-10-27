/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

bool vive_word_round_mask(uint64_t, uint64_t, uint64_t *);
static unsigned cases, refused;

static void check(uint64_t value, uint64_t mask)
{
    __uint128_t wide = (__uint128_t)value + mask;
    uint64_t result = 37;
    bool ok = vive_word_round_mask(value, mask, &result);
    assert(ok == (wide <= UINT64_MAX));
    assert(result == (ok ? ((uint64_t)wide & ~mask) : 37));
    cases++;
    refused += !ok;
}

int main(void)
{
    const uint64_t masks[] = { 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 23, 31, 47, 63, 95,
                               255, 256, 1023, UINT32_MAX, INT32_MAX, UINT64_C(1) << 63, UINT64_MAX };
    for (unsigned i = 0; i < sizeof(masks)/sizeof(*masks); i++) {
        uint64_t mask = masks[i];
        for (unsigned j = 0; j < 513; j++) {
            check(j, mask);
            check(UINT64_MAX - j, mask);
        }
        check(UINT64_MAX - mask, mask);
        if (mask) check(UINT64_MAX - mask + 1, mask);
    }
    uint64_t state = 19;
    for (unsigned i = 0; i < 65536; i++) {
        state = state*UINT64_C(6364136223846793005) + 1;
        uint64_t value = state;
        state = state*UINT64_C(6364136223846793005) + 1;
        check(value, state);
    }
    printf("cases=%u refused=%u\n", cases, refused);
}
