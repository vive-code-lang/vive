/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <fenv.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef struct { double cell[75]; } PolynomialBasis;
void fill_basis(PolynomialBasis *, PolynomialBasis *);
void fill_flat(double *, double *);
typedef bool (*Fill)(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_fill_le(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_fill_be(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);

bool vive_huge_window(uint8_t *, size_t);

static void check(Fill fill)
{
    double a[77] = {0}, b[77] = {0}, flat_a[75], flat_b[75];
    PolynomialBasis fixed_a, fixed_b;
    fill_basis(&fixed_a, &fixed_b);
    assert(fill((uint8_t *)a, sizeof a, (uint8_t *)b, sizeof b, 1, 8));
    assert(!memcmp(a + 1, fixed_a.cell, sizeof fixed_a.cell));
    assert(!memcmp(b + 1, fixed_b.cell, sizeof fixed_b.cell));
    assert(a[0] == 0 && a[76] == 0 && b[0] == 0 && b[76] == 0);

    fill_flat(flat_a, flat_b);
    assert(fill((uint8_t *)a, sizeof a, (uint8_t *)b, sizeof b, 0, 0));
    assert(!memcmp(a, flat_a, sizeof flat_a) && !memcmp(b, flat_b, sizeof flat_b));

    /* A shorter mutable view faults on the fifth store after four writes. */
    memset(a, 0, sizeof a);
    memset(b, 0, sizeof b);
    assert(!fill((uint8_t *)a, 4 * sizeof(double), (uint8_t *)b, sizeof b, 0, 0));
    assert(a[0] == 1 && a[1] == 1 && a[2] == 1 && a[3] == 1);
    assert(a[4] == 0 && b[0] == 0);
    assert(!vive_huge_window((uint8_t *)a, sizeof a));
}

int main(void)
{
    uint16_t one = 1;
    const int modes[] = { FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO };
    Fill fill = *(const uint8_t *)&one ? vive_fill_le : vive_fill_be;
    for (unsigned i = 0; i < sizeof modes / sizeof *modes; i++) {
        assert(!fesetround(modes[i]));
        check(fill);
    }
    puts("fixed and variable windows match the native layout in four rounding modes");
}
