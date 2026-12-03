/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* The installed wheel runs this oracle in a Release build. */
#undef NDEBUG
#include "ieee.h"
#include <assert.h>
#include <errno.h>
#include <fenv.h>
#include <stddef.h>

typedef bool row(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
extern row vive_row_add, vive_row_sub, vive_row_mul, vive_row_div, vive_row_chain, vive_row_ratio;

static uint32_t result_class(const uint8_t *p) {
    uint32_t bits = p[0] | (uint32_t)p[1]<<8 | (uint32_t)p[2]<<16 | (uint32_t)p[3]<<24;
    return (bits & 0x7fc00000u) == 0x7fc00000u ? 0x7fc00000u : bits;
}

/* A single-element call executes the checked scalar tail. Compare it with
   full groups, including simultaneous exceptions and a final short read. */
void binary_rows(void) {
    row *ops[] = {vive_row_add, vive_row_sub, vive_row_mul, vive_row_div, vive_row_chain};
    const uint32_t edge[] = {0, 0x80000000, 1, 0x007fffff, 0x00800000, 0x33800000,
        0x3f7fffff, 0x3f800001, 0x40400000, 0x7f7fffff, 0x7f800000, 0xff800000, 0x7f800123, 0xffc00456};
    enum { N = sizeof(edge)/sizeof(*edge), L = 33 };
    uint8_t x[L][4], y[L][4], single[L][4], packed[L+1][4];
    for (unsigned k = 0; k < sizeof(ops)/sizeof(*ops); ++k) {
        for (unsigned pair = 0; pair < N*N + N; ++pair) {
            for (unsigned i = 0; i < L; ++i) {
                unsigned index = pair < N*N ? pair : pair + 17*i;
                for (unsigned j = 0; j < 4; ++j) {
                    x[i][j] = edge[index % N] >> (8*j);
                    y[i][j] = edge[(index / N) % N] >> (8*j);
                }
            }
            memset(packed, 42, sizeof(packed));
            fenv_t start;
            feholdexcept(&start);
            if (pair >= N*N) feraiseexcept(FE_DIVBYZERO);
            vv_ieee_status initial = vv_ieee_status_read();
            errno = 79;
            for (unsigned i = 0; i < L; ++i)
                assert(ops[k](x[i], 4, y[i], 4, single[i], 4, 1));
            vv_ieee_status status = vv_ieee_status_read();
            assert(errno == 79);
            vv_ieee_status_restore(initial);
            errno = 79;
            assert(!ops[k](*x, sizeof(x), *y, sizeof(y), *packed, sizeof(packed), L+1));
            assert(errno == 79 && vv_ieee_status_read() == status);
            fesetenv(&start);
            if (ops[k] == vive_row_chain) assert(!memcmp(single, packed, sizeof(single)));
            for (unsigned i = 0; i < L; ++i)
                assert(result_class(single[i]) == result_class(packed[i]));
            assert(result_class(packed[L]) == 0x2a2a2a2a);
        }
    }

    /* Compare binary64 streams in both byte orders, including nonfinite replay. */
    const uint64_t wide[] = {0, 1, 1ull<<63, 0xbff0000000000001ull, 0x4008000000000000ull, 0x7fefffffffffffffull};
    uint8_t a[L][8], b[L][8], expected[L+1][8] = {{0}}, actual[L+1][8] = {{0}};
    for (unsigned k = 0; k < sizeof(wide)/sizeof(*wide); ++k) {
        fenv_t start;
        feholdexcept(&start);
        vv_ieee_status initial = vv_ieee_status_read();
        for (unsigned i = 0; i < L; ++i) {
            uint64_t value = wide[i % (sizeof(wide)/sizeof(*wide))];
            for (unsigned j = 0; j < 8; ++j) {
                a[i][j] = value >> (8*j);
                b[i][j] = wide[k] >> (8*j);
            }
            assert(vive_row_ratio(a[i], 8, b[i], 8, expected[i], 8, 1));
        }
        vv_ieee_status status = vv_ieee_status_read();
        vv_ieee_status_restore(initial);
        assert(!vive_row_ratio(*a, sizeof(a), *b, sizeof(b), *actual, sizeof(actual), L+1));
        assert(vv_ieee_status_read() == status && !memcmp(expected, actual, sizeof(actual)));
        fesetenv(&start);
    }
}
