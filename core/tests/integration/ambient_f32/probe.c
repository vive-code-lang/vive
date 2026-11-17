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
#include <sys/wait.h>
#include <unistd.h>
#endif
#pragma STDC FENV_ACCESS ON

bool vive_evaluate(uint64_t, uint64_t, uint64_t, uint64_t *);
void check_wide(void);
void check_half(void);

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
    check_wide();
    check_half();
    const int modes[] = {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
    const uint32_t cases[] = {0, 1, 0x80000000, 0x80000001, 0x3f000000,
        0x3fc00000, 0xbfc00000, 0x40200000, 0xc0200000, 0x3f800001, 0x7f800000,
        0x7fc12345, 0x4affffff, 0x4b000000, 0x4effffff, 0x4f000000, 0xcf000000, 0xcf000001};
    for (size_t m = 0; m < 4; ++m) {
        assert(fesetround(modes[m]) == 0);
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
    pid_t pid = fork();
    assert(pid >= 0);
    if (!pid) {
        feclearexcept(FE_ALL_EXCEPT);
        feenableexcept(FE_INVALID);
        vive_evaluate(1, 0, 0x7f800000, &untouched);
        _exit(0);
    }
    int status;
    assert(waitpid(pid, &status, 0) == pid && WIFSIGNALED(status) && WTERMSIG(status) == SIGFPE);
#endif
}
