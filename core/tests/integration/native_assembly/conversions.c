/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <fenv.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <string.h>

extern bool vive_convert(uint64_t, uint64_t, uint64_t, uint64_t *);
extern bool vive_convert_pair(uint64_t, uint64_t, uint64_t *, uint64_t *);

#if (defined(__riscv) && ((defined(__LP64__) && defined(__riscv_d)) || defined(__ILP32__))) || \
    (defined(__powerpc64__) && defined(__POWER8_VECTOR__)) || \
    (defined(__mips64) && defined(_MIPS_ARCH_MIPS64R2) && defined(__mips_hard_float)) || \
    (defined(__arm__) && defined(__ARM_EABI__)) || (defined(__i386__) && defined(__SSE2__))
/* These ABIs lower unsigned conversion through different instructions. Keep
 * the arithmetic-time oracle separate from the checked Surface call. */
static uint64_t abi_unsigned(double input) { return (uint64_t)input; }
static uint64_t (*volatile abi_cast)(double) = abi_unsigned;
#define COMPARE_ABI_UNSIGNED 1
static long long (*volatile abi_rintf)(float) = llrintf;
static long long (*volatile abi_rint)(double) = llrint;
#define COMPARE_ABI_ROUNDING 1
#endif

#if !defined(VIVE_DISABLE_ASM) && ( \
    (defined(__riscv) && defined(__riscv_flen)) || \
    (defined(__arm__) && defined(__ARM_FP) && defined(__ARM_EABI__)) || \
    (defined(__powerpc64__) && defined(__POWER8_VECTOR__)) || \
    (defined(__mips64) && defined(__mips_hard_float) && defined(__mips_isa_rev)) || \
    (defined(__i386__) && defined(__SSE2__)))
static int32_t abi_signed_word(float input) { return (int32_t)input; }
static int32_t (*volatile abi_signed_cast)(float) = abi_signed_word;
#define COMPARE_SIGNED_F32 1
#endif

static void expect(unsigned width, unsigned op, uint64_t bits, int64_t value, int raised)
{
    const uint64_t sentinel = UINT64_C(0xade1cafeed);
    uint64_t out = sentinel;
    feclearexcept(FE_ALL_EXCEPT);
    feraiseexcept(FE_DIVBYZERO);
    bool ok = vive_convert(width, op, bits, &out);
#ifdef COMPARE_SIGNED_F32
    if (width == 32 && op == 0) {
        int flags = fetestexcept(FE_ALL_EXCEPT);
        uint32_t low = (uint32_t)bits;
        float input;
        memcpy(&input, &low, sizeof(input));
        feclearexcept(FE_ALL_EXCEPT);
        feraiseexcept(FE_DIVBYZERO);
        value = abi_signed_cast(input);
        assert(ok && out == (uint64_t)value && flags == fetestexcept(FE_ALL_EXCEPT));
        return;
    }
#endif
#ifdef COMPARE_ABI_ROUNDING
/* Arm soft-float libm can retain nearest rounding even after fesetround. */
#if defined(VIVE_DISABLE_ASM) || (defined(__arm__) && !defined(__ARM_FP))
    const bool machine_round = false;
#else
    const bool machine_round = true;
#endif
    if (op == 2 && (machine_round || raised != FE_INVALID)) {
        int flags = fetestexcept(FE_ALL_EXCEPT);
        feclearexcept(FE_ALL_EXCEPT);
        feraiseexcept(FE_DIVBYZERO);
        if (width == 32) {
            uint32_t low = (uint32_t)bits;
            float input;
            memcpy(&input, &low, sizeof(input));
            value = abi_rintf(input);
        } else {
            double input;
            memcpy(&input, &bits, sizeof(input));
            value = abi_rint(input);
        }
        assert(ok && out == (uint64_t)value);
        assert(machine_round ? flags == fetestexcept(FE_ALL_EXCEPT) : (flags & FE_DIVBYZERO) != 0);
        return;
    }
#endif
#if defined(VIVE_DISABLE_ASM) || (!defined(__aarch64__) && !defined(__x86_64__))
    bool portable = true;
#elif defined(__x86_64__)
    bool portable = op == 3 && !__builtin_cpu_supports("sse4.1");
#else
    bool portable = false;
#endif
    if (portable) {
        if (raised == FE_INVALID) {
            assert(!ok && out == sentinel);
            return;
        }
        raised = -1; /* The checked fallback follows the host's elementary operations. */
    }
    assert(ok && out == (uint64_t)value);
    int flags = fetestexcept(FE_ALL_EXCEPT);
    assert(raised < 0 ? (flags & FE_DIVBYZERO) != 0 : flags == (raised | FE_DIVBYZERO));
}


static void unsigned_conversion(uint64_t bits, bool representable, uint64_t expected, int raised)
{
    uint64_t output = 123;
    feclearexcept(FE_ALL_EXCEPT);
    bool ok = vive_convert(64, 4, bits, &output);
#if defined(COMPARE_ABI_UNSIGNED) && !defined(VIVE_DISABLE_ASM)
    int flags = fetestexcept(FE_ALL_EXCEPT);
    double input;
    memcpy(&input, &bits, sizeof(input));
    feclearexcept(FE_ALL_EXCEPT);
    uint64_t native = abi_cast(input);
    assert(ok && output == native && flags == fetestexcept(FE_ALL_EXCEPT));
#elif defined(VIVE_DISABLE_ASM) || (!defined(__aarch64__) && !defined(__x86_64__))
    assert(ok == representable && output == (ok ? expected : 123));
#else
    assert(ok && output == expected && fetestexcept(FE_ALL_EXCEPT) == raised);
#endif
}

static void adjacent_unsigned_words(void)
{
    const uint64_t high = UINT64_C(0x41e0000000000000);
    const uint64_t one = UINT64_C(0x3ff0000000000000);
    uint64_t x = 0, y = 0;
    feclearexcept(FE_ALL_EXCEPT);
    assert(vive_convert(64, 5, high, &x) && x == UINT32_C(0x80000000));
#if defined(__x86_64__) && defined(__clang__) && !defined(__AVX512F__) && !defined(VIVE_DISABLE_ASM)
    assert(!fetestexcept(FE_INVALID));
#elif defined(__i386__) && defined(__SSE2__) && defined(__clang__) && !defined(VIVE_DISABLE_ASM)
    assert(fetestexcept(FE_INVALID));
#endif
    feclearexcept(FE_ALL_EXCEPT);
    assert(vive_convert_pair(high, one, &x, &y) && x == UINT32_C(0x80000000) && y == 1);
#if defined(__x86_64__) && defined(__clang__) && !defined(__AVX512F__) && !defined(VIVE_DISABLE_ASM)
    assert(fetestexcept(FE_INVALID));
#endif
#ifdef VIVE_DISABLE_ASM
    x = 17;
    y = 23;
    assert(!vive_convert_pair(one, UINT64_C(0x41f0000000000000), &x, &y));
    assert(x == 17 && y == 23);
#endif
}

int main(void)
{
    adjacent_unsigned_words();
    const uint64_t high = UINT64_C(1) << 63;
    unsigned_conversion(0, true, 0, 0);
#if defined(__x86_64__) && !defined(__AVX512F__)
    unsigned_conversion(UINT64_C(0x43e0000000000000), true, high, FE_INVALID);
    unsigned_conversion(UINT64_C(0x43f0000000000000), false, high, FE_INVALID);
    unsigned_conversion(UINT64_C(0x7ff8000000000042), false, high, FE_INVALID);
#else
    unsigned_conversion(UINT64_C(0x43e0000000000000), true, high, 0);
    unsigned_conversion(UINT64_C(0x43f0000000000000), false, UINT64_MAX, FE_INVALID);
#if defined(__aarch64__)
    unsigned_conversion(UINT64_C(0x7ff8000000000042), false, 0, FE_INVALID);
#else
    unsigned_conversion(UINT64_C(0x7ff8000000000042), false, UINT64_MAX, FE_INVALID);
#endif
#endif

    const uint64_t minus_1_5[] = {UINT32_C(0xbfc00000), UINT64_C(0xbff8000000000000)};
    const uint64_t inf[] = {UINT32_C(0x7f800000), UINT64_C(0x7ff0000000000000)};
    const uint64_t nan[] = {UINT32_C(0x7fc00001), UINT64_C(0x7ff8000000000001)};
    const uint64_t limit[] = {UINT32_C(0x5f000000), UINT64_C(0x43e0000000000000)};
    const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    const int64_t rounded[] = {-2, -2, -1, -1};
#if defined(__aarch64__)
    const int64_t invalid_nan = 0, overflow32 = INT32_MAX, overflow64 = INT64_MAX;
    const int floor_flags = FE_INEXACT;
#else
    const int64_t invalid_nan = INT64_MIN, overflow32 = INT32_MIN, overflow64 = INT64_MIN;
    const int floor_flags = 0;
#endif
    for (int j = 0; j < 4; ++j) {
        assert(!fesetround(modes[j]));
        for (int i = 0; i < 2; ++i) {
            unsigned width = i ? 64 : 32;
            expect(width, 0, minus_1_5[i], -1, FE_INEXACT);
            expect(width, 1, minus_1_5[i], -1, FE_INEXACT);
            expect(width, 2, minus_1_5[i], rounded[j], FE_INEXACT);
            expect(width, 0, inf[i], overflow32, FE_INVALID);
            expect(width, 1, limit[i], overflow64, FE_INVALID);
            expect(width, 2, nan[i], invalid_nan, FE_INVALID);
        }
        /* An already-integral input near INT64_MAX must not acquire inexact
         * from an intermediate floating division on 32-bit ARM. */
        expect(64, 2, UINT64_C(0x43dfffffffffffff), INT64_MAX - 1023, 0);
        expect(32, 2, UINT32_C(0x5f000000), overflow64, FE_INVALID);
        expect(64, 3, minus_1_5[1], -2, floor_flags);
        expect(64, 3, limit[1], overflow64, FE_INVALID);
        assert(fegetround() == modes[j]);
    }
    return 0;
}
