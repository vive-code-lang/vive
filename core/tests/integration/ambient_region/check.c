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
bool vive_strided_energy(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_encoded_energy(const uint8_t *, size_t, uint64_t *);
bool vive_relative_sample(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_magnitude_le(uint8_t *, size_t, uint64_t);
bool vive_magnitude_be(uint8_t *, size_t, uint64_t);
bool vive_cast_le(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_cast_be(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
void reference_precision_window(double *, const double *, size_t);
void reference_magnitude(float *, float);
float reference_relative_sample(const float *, uint64_t, float);
void reference_energy(double *, const double *, uint64_t, uint64_t);
double reference_one(double, double);

void check_region_integers(void);

int main(void)
{
    check_region_integers();
    const uint16_t one = 1;
    bool (*native_energy)(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *) =
        *(const uint8_t *)&one ? vive_energy : vive_network_energy;
    bool (*magnitude)(uint8_t *, size_t, uint64_t) = *(const uint8_t *)&one ? vive_magnitude_le : vive_magnitude_be;
    bool (*cast_window)(const uint8_t *, size_t, uint8_t *, size_t, uint64_t) =
        *(const uint8_t *)&one ? vive_cast_le : vive_cast_be;
    const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    const uint32_t weights[] = {0, 0x80000000, 0x40400000, 0xc0400000, 0x7fc00032, 0xff800021};
    float native_weights[sizeof weights / sizeof *weights];
    uint8_t wire_weights[sizeof weights];
    memcpy(native_weights, weights, sizeof weights);
    for (size_t i = 0; i < sizeof weights; ++i) wire_weights[i] = weights[i / 4] >> (8 * (i % 4));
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
        const uint64_t cast_cases[] = {
            UINT64_C(0x3ff0000010000000), UINT64_C(0xbff0000010000000), /* ±(1 + 2^-24) */
            UINT64_C(0x8000000000000000), UINT64_C(0x7ff0000000000041), /* -0, signaling NaN */
        };
        for (size_t i = 0; i < sizeof cast_cases / sizeof *cast_cases; ++i) {
            double values[2] = {0}, expected[2], actual[2];
            memcpy(&values[1], &cast_cases[i], sizeof(double));
            feclearexcept(FE_ALL_EXCEPT);
            reference_precision_window(expected, values, 2);
            int flags = fetestexcept(FE_ALL_EXCEPT);
            feclearexcept(FE_ALL_EXCEPT);
            assert(cast_window((const uint8_t *)values, sizeof values, (uint8_t *)actual, sizeof actual, 2));
            assert(memcmp(actual, expected, sizeof actual) == 0 && fetestexcept(FE_ALL_EXCEPT) == flags);
        }
        const uint32_t terms[] = {0x7fc91a2b, 0xfffb2a19, 0xff800021, 0x80000000};
        for (unsigned i = 0; i < sizeof terms / sizeof *terms; ++i) {
            uint32_t cell = terms[i], term = terms[(i + 1) % 4];
            float expected, x;
            memcpy(&expected, &cell, 4);
            memcpy(&x, &term, 4);
            feclearexcept(FE_ALL_EXCEPT);
            reference_magnitude(&expected, x);
            int flags = fetestexcept(FE_ALL_EXCEPT);
            feclearexcept(FE_ALL_EXCEPT);
            assert(magnitude((uint8_t *)&cell, 4, term));
            assert(memcmp(&cell, &expected, 4) == 0 && fetestexcept(FE_ALL_EXCEPT) == flags);
        }
        for (size_t i = 0; i < sizeof weights / sizeof *weights; ++i) {
            feclearexcept(FE_ALL_EXCEPT);
            float ratio = reference_relative_sample(native_weights, i, 1.f);
            uint32_t expected_bits;
            memcpy(&expected_bits, &ratio, sizeof ratio);
            int flags = fetestexcept(FE_ALL_EXCEPT);
            feclearexcept(FE_ALL_EXCEPT);
            uint64_t result = 0;
            assert(vive_relative_sample(wire_weights, sizeof weights, i, 0x3f800000, &result));
            assert(result == expected_bits && fetestexcept(FE_ALL_EXCEPT) == flags);
        }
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
    _Alignas(float) uint8_t wire[6] = {0xa5, 0x3f, 0x80, 0, 0, 0x5a};
    assert(vive_magnitude_be(wire + 1, 4, 0xc0000000));
    assert(memcmp(wire, (const uint8_t[]){0xa5, 0x40, 0x40, 0, 0, 0x5a}, sizeof wire) == 0);
    assert(!vive_magnitude_be(wire + 1, 3, 0xc0000000));
    assert(memcmp(wire, (const uint8_t[]){0xa5, 0x40, 0x40, 0, 0, 0x5a}, sizeof wire) == 0);
    const uint8_t network_result[8] = {0x40, 0x19, 0, 0, 0, 0, 0, 0}; /* 1.5² + (-2)² */
    assert(vive_network_energy(network_input, 16, output + 1, 8, 1, 2, &result));
    assert(result == 1 && memcmp(output + 1, network_result, 8) == 0);
    const uint8_t terms[8] = {0, 0, 0xc0, 0x3f, 0, 0, 0, 0xc0};
    assert(vive_seeded_energy(terms, sizeof terms, 2, 0x3f800000, &result));
    assert(result == 0x40e80000);
    assert(!vive_seeded_energy(terms, sizeof terms, 3, 0x3f800000, &result));
    assert(result == 0x40e80000);
    uint8_t energy[4];
    assert(vive_strided_energy(terms, sizeof terms, energy, 4, 5, &result));
    assert(result == 3 && memcmp(energy, (const uint8_t[]){0, 0, 0x10, 0x40}, 4) == 0);
    /* Clearing the previous sum precedes the refused division. */
    assert(!vive_strided_energy(terms, sizeof terms, energy, 4, 0, &result));
    assert(result == 3 && memcmp(energy, (const uint8_t[4]){0}, 4) == 0);
    assert(vive_encoded_energy((const uint8_t[]){0, 0, 0, 0x80}, 4, &result));
    assert(result == UINT64_C(0x41e0000000000000)); /* uint32(2^31) and float32(-0) */
    assert(fesetround(FE_TONEAREST) == 0);
    puts("nested energy, four rounding modes, exact flags, partial writes and alias refusal matched");
}
