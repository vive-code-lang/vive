/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <fenv.h>
#include <stdbool.h>
#include <stdint.h>
#include <string.h>

bool vive_integer_projection(const uint8_t *, size_t, uint8_t *, size_t, uint64_t,
                             uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_signed_samples(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
void reference_projection(float *, const float *, uint64_t, uint64_t, uint64_t, int64_t, uint64_t);

static void write_word(uint8_t *p, uint64_t word, unsigned count)
{
    for (unsigned j = 0; j < count; j++) p[j] = word >> (8 * j);
}

void check_region_integers(void)
{
    const uint64_t starts[][3] = {
        { 0, 4, 16 }, { UINT64_MAX - 8, 4, 16 }, { UINT64_C(0xffffffff80000000), 0, 16 },
        { INT32_MAX - 1, 1, 2 }, { 0, UINT32_MAX - 2, 3 },
        { UINT64_C(0xffffffff), 0, 0 }, { 0, UINT64_C(1) << 32, 0 },
        /* Only the first input is outside the canonical range. */
        { UINT64_C(0xffffffff7fffffff), 0, 0 }, { 0, UINT64_MAX, 0 },
    };
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    float in[16], out_samples[16];
    uint8_t wire[64], wanted[64], actual[64];
    for (unsigned i = 0; i < 16; i++) {
        uint32_t bits = UINT32_C(0x3f00e353) + i * 11771;
        memcpy(&in[i], &bits, sizeof(bits));
        write_word(wire + 4 * i, bits, 4);
    }
    for (unsigned m = 0; m < 4; m++) {
        assert(fesetround(modes[m]) == 0);
        for (unsigned j = 0; j < sizeof(starts) / sizeof(*starts); j++) {
            uint64_t first = starts[j][0], initial = starts[j][1], valid = starts[j][2];
            const int64_t base = INT64_C(-12345678987654321);
            memset(wanted, 0x59, sizeof(wanted));
            memset(actual, 0x59, sizeof(actual));
            feclearexcept(FE_ALL_EXCEPT);
            reference_projection(out_samples, in, valid, first, initial, base, UINT64_MAX);
            int flags = fetestexcept(FE_ALL_EXCEPT);
            for (unsigned i = 0; i < valid; ++i) {
                uint32_t bits;
                memcpy(&bits, &out_samples[i], sizeof(bits));
                write_word(wanted + 4 * i, bits, 4);
            }
            feclearexcept(FE_ALL_EXCEPT);
            bool success = vive_integer_projection(wire, sizeof(wire), actual, sizeof(actual), first,
                                                    initial, (uint64_t)base, UINT64_MAX, 16);
            assert(fetestexcept(FE_ALL_EXCEPT) == flags);
            assert(success == (valid == 16));
            assert(!memcmp(actual, wanted, sizeof(wanted)));
        }
        /* Refusal before the first sample leaves sticky flags untouched.
           The same refusal one iteration later keeps that division by zero. */
        for (unsigned valid = 0; valid <= 1; valid++) {
            uint64_t first = (uint64_t)INT32_MAX + 1 - valid;
            feclearexcept(FE_ALL_EXCEPT);
            feraiseexcept(FE_OVERFLOW);
            assert(!vive_integer_projection(wire, sizeof(wire), actual, sizeof(actual), first, 0, 1, 0, 2));
            assert(!!fetestexcept(FE_DIVBYZERO) == valid);
            assert(fetestexcept(FE_OVERFLOW));
        }
    }
    uint8_t signed_words[8], out[16], expected[16];
    write_word(signed_words, 1, 4);
    write_word(signed_words + 4, UINT32_C(0x80000000), 4);
    memset(out, 0xb4, sizeof(out));
    memset(expected, 0xb4, sizeof(expected));
    write_word(expected, UINT64_C(0x3ff0000000000000), 8);
    assert(!vive_signed_samples(signed_words, sizeof(signed_words), out, sizeof(out), 2));
    assert(!memcmp(out, expected, sizeof(out)));
}
