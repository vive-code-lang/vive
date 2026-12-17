#define _GNU_SOURCE
/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <fenv.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <string.h>
#ifdef __GLIBC__
#include <signal.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>
#include "vive_after_projection.c"
enum trap_case { ambient_row, magnitude, called_magnitude, projected_row, indexed_cells };
static void trap_prefix(enum trap_case test);
#endif
#if defined(__x86_64__)
#include <xmmintrin.h>
#endif
#pragma STDC FENV_ACCESS ON

bool vive_evaluate(uint64_t, uint64_t, uint64_t, uint64_t *);
void check_wide(void);
void check_cost(void);
void check_half(void);
void binary_rows(void);
bool vive_row_cells(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_row_shift(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_row_reciprocal(uint8_t *, size_t, uint64_t);
bool vive_row_magnitude(uint8_t *, size_t, uint64_t);
bool vive_row_called_magnitude(uint8_t *, size_t, uint64_t);
bool vive_row_chain(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t);

bool vive_repeated_invalid(uint8_t *, size_t);
bool vive_exact_cancellation(uint8_t *, size_t);
bool vive_compare_constants(uint64_t *);

bool vive_row_sums(uint8_t *, size_t, uint64_t);
bool vive_row_nested_sums(uint8_t *, size_t, uint64_t);

static void folded_rows(void) {
    /* The two windows overlap. The first cancellation leaves a subnormal
       that the next lap clears along with its own subnormal input. */
    uint32_t data[] = {0, 0x00800001, 0x80800000, 1, 0x00800000, 1, 0x00800000, 0x80000001, 0x00800000};
    uint8_t *ptr = (uint8_t *)data;
    assert(vive_row_sums(ptr, sizeof(data), 5));
    assert(data[1] == 0x00800000 && data[2] == 0x01400000);

    /* The first row adds opposite infinities just before the final read
       in the other row refuses. Neither total has been published. */
    const uint32_t opposites[] = {0, 0x7f800000, 0, 0, 0, 0xff800000, 0, 0, 0};
    memcpy(data, opposites, sizeof(data));
    feclearexcept(FE_ALL_EXCEPT);
    assert(!vive_row_sums(ptr, sizeof(data) - 1, 5));
    assert(fetestexcept(FE_INVALID) && !memcmp(data, opposites, sizeof(data)));

    data[1] = 0x7f812345;
    feclearexcept(FE_ALL_EXCEPT);
    assert(vive_row_sums(ptr, sizeof(data), 5));
    assert(fetestexcept(FE_INVALID) && data[1] == 0x7fc12345 && data[2] == 0xff800000);
    data[1] = 0x7f812345;
    feclearexcept(FE_ALL_EXCEPT);
    assert(vive_row_nested_sums(ptr, sizeof(data), 5));
    assert(!fetestexcept(FE_INVALID) && !(data[1] & 0x7fffffff) && !(data[2] & 0x7fffffff));
}

static int prior_invalid;

bool set_downward(uint64_t *next) {
    prior_invalid = fetestexcept(FE_INVALID);
    feclearexcept(FE_ALL_EXCEPT);
    *next = 32;
    return fesetround(FE_DOWNWARD) == 0;
}

static void repeated_rows(void) {
    uint8_t out[256];
    fenv_t saved;
    feholdexcept(&saved);
    assert(vive_repeated_invalid(out, sizeof(out)));
    assert(prior_invalid && fetestexcept(FE_INVALID));
    assert(fesetround(FE_TONEAREST) == 0);
    assert(vive_exact_cancellation(out, sizeof(out)));
    for (size_t i = 0; i < sizeof(out); ++i)
        assert(out[i] == (i >= 128 && i % 4 == 3 ? 0x80 : 0));
    fesetenv(&saved);
}

static float decode(uint32_t bits) {
    float x;
    memcpy(&x, &bits, sizeof(x));
    return x;
}

static bool reference(unsigned op, uint64_t a, uint32_t b, uint64_t *out) {
    if (op < 2) {
        if (op == 0 && a > UINT32_MAX) return false;
        float value = op == 0 ? (float)(uint32_t)a : decode(a) * decode(b);
        uint32_t bits;
        memcpy(&bits, &value, sizeof(bits));
        *out = bits;
        return true;
    }
    if (a > 0xcf000000 || (a >= 0x4f000000 && a < 0x80000000)) return false;
    *out = op == 2 ? (int32_t)decode(a) : lrintf(decode(a));
    return true;
}

static void compare_constants(void) {
    uint64_t result;
    fenv_t saved;
    feholdexcept(&saved);
    assert(fesetenv(FE_DFL_ENV) == 0);
    assert(vive_compare_constants(&result) && result == 1);
    assert(fetestexcept(FE_INVALID));
#if defined(__x86_64__)
    _mm_setcsr(_mm_getcsr() | 0x40); /* Treat subnormal inputs as zero. */
    assert(vive_compare_constants(&result) && !result);
#endif
    fesetenv(&saved);
}

int main(void) {
    compare_constants();
    repeated_rows();
    uint8_t row[33*4] = {0};
    /* Disjoint halves allow one full group of staged results. */
    assert(vive_row_shift(row, sizeof(row), 16*4, 16));
    for (size_t i = 16; i < 32; ++i)
        assert(memcmp(row + i*4, (uint8_t[]){0, 0, 0x80, 0x3f}, 4) == 0);
    /* Each lap must see the preceding store. The final word is 32.0f. */
    assert(vive_row_shift(row, sizeof(row), 4, 32));
    assert(memcmp(row + 32*4, (uint8_t[]){0, 0, 0, 0x42}, 4) == 0);
    uint8_t cells[33*4] = {0};
    const uint8_t one[] = {0, 0, 0x80, 0x3f};
    assert(!vive_row_cells(cells, sizeof(cells) - 1, 16, 0, 20));
    for (size_t i = 0; i < 33; ++i)
        assert(memcmp(cells + 4*i, i >= 16 && i < 32 ? one : (uint8_t[4]){0}, 4) == 0);

    /* Scaling an oversized index refuses. Adding the starting offset wraps first. */
    assert(!vive_row_cells(cells, sizeof(cells), UINT64_C(1) << 62, 0, 16));
    assert(memcmp(cells, (uint8_t[4]){0}, 4) == 0);
    assert(vive_row_cells(cells, sizeof(cells), UINT64_MAX, 1, 16));
    assert(memcmp(cells, one, 4) == 0);
    check_wide();
    check_half();
    const int modes[] = {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
    const uint32_t cases[] = {0, 1, 0x80000000, 0x80000001, 0x3f000000,
        0x3fc00000, 0xbfc00000, 0x40200000, 0xc0200000, 0x3f800001, 0x7f800000,
        0x7fc12345, 0x4affffff, 0x4b000000, 0x4effffff, 0x4f000000, 0xcf000000, 0xcf000001};
    for (size_t m = 0; m < 4; ++m) {
        assert(fesetround(modes[m]) == 0);
        binary_rows();
        for (unsigned negate = 0; negate < 2; ++negate) {
            uint32_t out[8] = {0, 0x80000000, 0x7f800000, 0xff800000,
                               0x3f800000, 0xbf800000, 0x40000000, 0xc0000000};
            const uint32_t reciprocal[8] = {0x7f800000, 0xff800000, 0, 0x80000000,
                                            0x3f800000, 0xbf800000, 0x3f000000, 0xbf000000};
            feclearexcept(FE_ALL_EXCEPT);
            assert(vive_row_reciprocal((uint8_t *)out, sizeof(out), negate));
            assert(fetestexcept(FE_ALL_EXCEPT) == FE_DIVBYZERO);
            for (unsigned i = 0; i < 8; ++i)
                assert(out[i] == (reciprocal[i] ^ (negate << 31)));
        }
        folded_rows();
        check_cost();
#if defined(__x86_64__)
        unsigned saved = _mm_getcsr();
        const unsigned subnormal[] = {0x40, 0x8000, 0x8040};
        for (unsigned i = 0; i < 3; ++i) {
            _mm_setcsr(saved | subnormal[i]);
            binary_rows();
            check_cost();
        }
        _mm_setcsr(saved);
#endif
        for (unsigned op = 0; op < 4; ++op)
            for (size_t i = 0; i < sizeof(cases)/sizeof(cases[0]); ++i)
                for (size_t j = 0; j < (op == 1 ? sizeof(cases)/sizeof(cases[0]) : 1); ++j) {
                    uint64_t want = 0x739, got = want;
                    assert(feclearexcept(FE_ALL_EXCEPT) == 0);
                    assert(feraiseexcept(FE_DIVBYZERO) == 0);
                    bool expected = reference(op, cases[i], cases[j], &want);
                    int flags = fetestexcept(FE_ALL_EXCEPT);
                    assert(feclearexcept(FE_ALL_EXCEPT) == 0);
                    assert(feraiseexcept(FE_DIVBYZERO) == 0);
                    assert(vive_evaluate(op, cases[i], cases[j], &got) == expected);
                    assert(got == want && fegetround() == modes[m] && fetestexcept(FE_ALL_EXCEPT) == flags);
                }
    }
    uint64_t untouched = 143;
    assert(!vive_evaluate(0, UINT64_C(1) << 32, 0, &untouched) && untouched == 143);
#ifdef __GLIBC__
    /* Some targets (including Neoverse V2) cannot unmask FE_INVALID. */
    feclearexcept(FE_ALL_EXCEPT);
    if (feenableexcept(FE_INVALID) < 0) return 0;
    fedisableexcept(FE_INVALID);
    trap_prefix(ambient_row);
    trap_prefix(magnitude);
    trap_prefix(called_magnitude);
    trap_prefix(projected_row);
    trap_prefix(indexed_cells);
#endif
}

#ifdef __GLIBC__
static uint64_t unmask_invalid(const void *size) {
    feenableexcept(FE_INVALID);
    return *(const uint64_t *)size;
}

static void trap_prefix(enum trap_case test) {
    /* Lane five traps on the addition in (+inf * -1) + inf. */
    uint8_t x[32*4] = {0}, y[32*4] = {[5*4+2] = 0x80, [5*4+3] = 0xbf};
    for (size_t i = 0; i < 32; ++i) x[4*i+3] = 0x80;
    x[5*4+2] = 0x80;
    x[5*4+3] = 0x7f;
    uint8_t *out = mmap(NULL, sizeof(x), PROT_READ | PROT_WRITE, MAP_ANONYMOUS | MAP_SHARED, -1, 0);
    assert(out != MAP_FAILED);
    const bool in_place = test == magnitude || test == called_magnitude;
    if (in_place) {
        /* The first five stores clear the sign of -0 before a signaling NaN. */
        x[5*4] = 1;
        memcpy(out, x, sizeof(x));
    }
    pid_t pid = fork();
    assert(pid >= 0);
    if (!pid) {
        feclearexcept(FE_ALL_EXCEPT);
        if (in_place) {
            feenableexcept(FE_INVALID);
            (test == magnitude ? vive_row_magnitude : vive_row_called_magnitude)(out, 32, 0);
        } else if (test != ambient_row) {
            assert(fesetenv(FE_DFL_ENV) == 0);
            /* A Rust host accessor can change controls after entry admission. */
            const struct vv_host_api api = {.field_0_0 = unmask_invalid};
            /* An odd count uses dynamically indexed cells. Its first product
               traps on sNaN before the short second read can refuse. */
            const bool cells = test == indexed_cells;
            if (cells) x[5*4] = 1;
            const uint64_t count = cells ? 31 : 32;
            vive_after_projection(&api, &count, x, sizeof(x), y, cells ? 5*4 : sizeof(y), out, sizeof(x));
        } else {
            feenableexcept(FE_INVALID);
            vive_row_chain(x, sizeof(x), y, sizeof(y), out, sizeof(x), 32);
        }
        _exit(0);
    }
    int status;
    assert(waitpid(pid, &status, 0) == pid && WIFSIGNALED(status) && WTERMSIG(status) == SIGFPE);
    if (in_place) memset(x, 0, 5*4);
    else memset(x+5*4, 0, sizeof(x)-5*4);
    assert(memcmp(out, x, sizeof(x)) == 0);
    munmap(out, sizeof(x));
}
#endif
