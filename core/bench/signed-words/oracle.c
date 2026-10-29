#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

typedef bool shift_fn(uint64_t, uint64_t, uint64_t, uint64_t *);
extern shift_fn vive_shift8, vive_shift16, vive_shift32, vive_shift64;
extern bool vive_i64_clamp(uint64_t, uint64_t, uint64_t, uint64_t *);

/* Fill high bits explicitly; the shift amount is always smaller than 64. */
static uint64_t expected(uint64_t value, unsigned width, unsigned shift) {
    uint64_t mask = UINT64_MAX >> (64 - width);
    uint64_t sign = UINT64_C(1) << (width - 1);
    value &= mask;
    if (value & sign) value |= ~mask;
    if (!shift) return value;
    return (value >> shift) | ((value >> 63) ? UINT64_MAX << (64 - shift) : 0);
}

static void check(shift_fn *run, unsigned width, uint64_t value) {
    uint64_t counts[] = {0, 1, width - 1, width, width + 1, 2 * width - 1, 127, UINT64_MAX};
    for (size_t i = 0; i < sizeof counts / sizeof counts[0]; ++i) {
        uint64_t output, count = counts[i];
        assert(run(value, count, 1, &output) && output == expected(value, width, 0));
        assert(run(value, count, 0, &output) && output == expected(value, width, (unsigned)(count % width)));
    }
}

static void check_clamp(void) {
    const int64_t values[] = {INT64_MIN, -1, 0, 1, INT64_MAX};
    size_t count = sizeof values / sizeof values[0];
    for (size_t i = 0; i < count; ++i) {
        for (size_t j = 0; j < count; ++j) {
            for (size_t k = 0; k < count; ++k) {
                int64_t value = values[i], lower = values[j], upper = values[k];
                uint64_t result = 42;
                bool ok = vive_i64_clamp(value, lower, upper, &result);
                assert(ok == (lower <= upper));
                int64_t expected = value < lower ? lower : value > upper ? upper : value;
                assert(result == (ok ? (uint64_t)expected : 42));
            }
        }
    }
}

int main(void) {
    shift_fn *run[] = {vive_shift8, vive_shift16, vive_shift32, vive_shift64};
    uint64_t rng = 17;
    for (unsigned i = 0; i < 4; ++i) {
        unsigned width = 8U << i;
        uint64_t mask = UINT64_MAX >> (64 - width), sign = UINT64_C(1) << (width - 1);
        uint64_t limit = width <= 16 ? UINT64_C(1) << width : 65536;
        for (uint64_t x = 0; x < limit; ++x) {
            rng = rng * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
            check(run[i], width, width <= 16 ? x | (rng & ~mask) : rng);
        }
        uint64_t edges[] = {0, 1, sign - 1, sign, sign + 1, mask - 1, mask, UINT64_MAX};
        for (size_t j = 0; j < sizeof edges / sizeof edges[0]; ++j) check(run[i], width, edges[j]);
    }
    puts("3,150,336 native signed operation checks passed");
    check_clamp();
    puts("125 signed clamp cases passed");
}
