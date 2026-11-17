/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <fenv.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

bool vive_energy(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_network_energy(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_seeded_energy(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
void reference_energy(double *, const double *, uint64_t, uint64_t);
double reference_one(double, double);

int main(void)
{
    const uint16_t one = 1;
    bool (*native_energy)(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *) =
        *(const uint8_t *)&one ? vive_energy : vive_network_energy;
    const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    const unsigned widths[] = {0, 1, 3, 7, 12, 19, 48};
    double samples[144], expected[3];
    uint64_t bits = UINT64_C(0x2574a63b1189af);
    for (unsigned i = 0; i < 144; i++) {
        bits = bits * UINT64_C(6364136223846793005) + 1;
        uint64_t word = (bits & UINT64_C(0x800fffffffffffff)) | UINT64_C(0x3ff0000000000000);
        memcpy(&samples[i], &word, 8);
    }
    uint8_t source[sizeof samples + 1], output[26];
    memcpy(source + 1, samples, sizeof samples);
    for (unsigned m = 0; m < 4; m++) {
        assert(fesetround(modes[m]) == 0);
        for (unsigned k = 0; k < sizeof widths / sizeof *widths; k++) {
            const unsigned width = widths[k];
            uint64_t result = UINT64_MAX;
            memset(output, 0xa5, sizeof output);
            feclearexcept(FE_ALL_EXCEPT);
            reference_energy(expected, samples, 3, width);
            const int flags = fetestexcept(FE_ALL_EXCEPT);
            feclearexcept(FE_ALL_EXCEPT);
            assert(native_energy(source + 1, 24 * width, output + 1, 24, 3, width, &result));
            assert(result == 3 && memcmp(output + 1, expected, 24) == 0);
            assert(output[0] == 0xa5 && output[25] == 0xa5 && fetestexcept(FE_ALL_EXCEPT) == flags);

            if (width) {
                result = UINT64_MAX;
                memset(output, 0xa5, sizeof output);
                double prefix = 0;
                for (unsigned col = 0; col < width; col++)
                    prefix = reference_one(prefix, samples[col]);
                assert(!native_energy(source + 1, 16 * width - 1, output + 1, 24, 3, width, &result));
                assert(result == UINT64_MAX && memcmp(output + 1, &prefix, 8) == 0);
                for (unsigned i = 9; i < sizeof output; i++) assert(output[i] == 0xa5);
            }
        }
    }
    uint64_t result = UINT64_MAX;
    assert(!native_energy(source + 1, 24, source + 1, 8, 1, 3, &result));
    assert(result == UINT64_MAX && memcmp(source + 1, samples, sizeof samples) == 0);
    const uint8_t network_input[16] = {0x3f, 0xf8, 0, 0, 0, 0, 0, 0, 0xc0, 0, 0, 0, 0, 0, 0, 0};
    const uint8_t network_result[8] = {0x40, 0x19, 0, 0, 0, 0, 0, 0}; /* 1.5² + (-2)² */
    assert(vive_network_energy(network_input, 16, output + 1, 8, 1, 2, &result));
    assert(result == 1 && memcmp(output + 1, network_result, 8) == 0);
    const uint8_t terms[8] = {0, 0, 0xc0, 0x3f, 0, 0, 0, 0xc0};
    assert(vive_seeded_energy(terms, sizeof terms, 2, 0x3f800000, &result));
    assert(result == 0x40e80000);
    assert(!vive_seeded_energy(terms, sizeof terms, 3, 0x3f800000, &result));
    assert(result == 0x40e80000);
    assert(fesetround(FE_TONEAREST) == 0);
    puts("nested energy, four rounding modes, exact flags, partial writes and alias refusal matched");
}
