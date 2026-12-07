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
static void trap_prefix(bool via_projection);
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
bool vive_row_shift(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_row_chain(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t);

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

int main(void) {
    uint8_t row[33*4] = {0};
    /* Disjoint halves allow one full group of staged results. */
    assert(vive_row_shift(row, sizeof(row), 16*4, 16));
    for (size_t i = 16; i < 32; ++i)
        assert(memcmp(row + i*4, (uint8_t[]){0, 0, 0x80, 0x3f}, 4) == 0);
    /* Each lap must see the preceding store. The final word is 32.0f. */
    assert(vive_row_shift(row, sizeof(row), 4, 32));
    assert(memcmp(row + 32*4, (uint8_t[]){0, 0, 0, 0x42}, 4) == 0);
    check_wide();
    check_half();
    const int modes[] = {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
    const uint32_t cases[] = {0, 1, 0x80000000, 0x80000001, 0x3f000000,
        0x3fc00000, 0xbfc00000, 0x40200000, 0xc0200000, 0x3f800001, 0x7f800000,
        0x7fc12345, 0x4affffff, 0x4b000000, 0x4effffff, 0x4f000000, 0xcf000000, 0xcf000001};
    for (size_t m = 0; m < 4; ++m) {
        assert(fesetround(modes[m]) == 0);
        binary_rows();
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
    trap_prefix(false);
    trap_prefix(true);
#endif
}

#ifdef __GLIBC__
static uint64_t unmask_invalid(const void *size) {
    feenableexcept(FE_INVALID);
    return *(const uint64_t *)size;
}

static void trap_prefix(bool via_projection) {
    /* Lane five traps on the addition in (+inf * -1) + inf. */
    uint8_t x[32*4] = {0}, y[32*4] = {[5*4+2] = 0x80, [5*4+3] = 0xbf};
    for (size_t i = 0; i < 32; ++i) x[4*i+3] = 0x80;
    x[5*4+2] = 0x80;
    x[5*4+3] = 0x7f;
    uint8_t *out = mmap(NULL, sizeof(x), PROT_READ | PROT_WRITE, MAP_ANONYMOUS | MAP_SHARED, -1, 0);
    assert(out != MAP_FAILED);
    pid_t pid = fork();
    assert(pid >= 0);
    if (!pid) {
        feclearexcept(FE_ALL_EXCEPT);
        if (via_projection) {
            assert(fesetenv(FE_DFL_ENV) == 0);
            /* A Rust host accessor can change controls after entry admission. */
            const struct vv_host_api api = {.field_0_0 = unmask_invalid};
            const uint64_t count = 32;
            vive_after_projection(&api, &count, x, sizeof(x), y, sizeof(y), out, sizeof(x));
        } else {
            feenableexcept(FE_INVALID);
            vive_row_chain(x, sizeof(x), y, sizeof(y), out, sizeof(x), 32);
        }
        _exit(0);
    }
    int status;
    assert(waitpid(pid, &status, 0) == pid && WIFSIGNALED(status) && WTERMSIG(status) == SIGFPE);
    for (size_t i = 0; i < sizeof(x); ++i)
        assert(out[i] == (i < 5*4 && i % 4 == 3 ? 0x80 : 0));
    munmap(out, sizeof(x));
}
#endif
