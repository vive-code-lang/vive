/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include <fenv.h>
#include <stdint.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/mem.h"
#include <amix_precision.h>

/* Exercise a genuinely rounded intermediate even on a fused provider. */
#define SPLIT(name, T)                                                   \
    static av_noinline void name(T *dst, const T *src, T gain, int n)     \
    {                                                                    \
        for (int i = 0; i < n; ++i) {                                    \
            volatile T product = src[i] * gain;                          \
            dst[i] += product;                                           \
        }                                                                \
    }
SPLIT(split32, float)
SPLIT(split64, double)

static void compare(const AVFloatDSPContext *dsp, int wide, uint64_t profile, uint32_t gain)
{
    _Alignas(64) float x[16], y[16];
    _Alignas(64) double xd[16], yd[16];
    for (int i = 0; i < 16; ++i) {
        /* One rounding witness and pairs of distinguishable quiet/signaling NaNs. */
        x[i] = i & 1 ? av_int2float(0x7f800013 | ((i & 4) ? 0x400000 : 0)) : 0x1.000002p0f;
        y[i] = i & 2 ? av_int2float(0xff800017 | ((i & 8) ? 0x400000 : 0)) : -0x1.000004p0f;
        xd[i] = i & 1 ? av_int2double(UINT64_C(0x7ff0000000000013) | ((i & 4) ? UINT64_C(1) << 51 : 0)) : 0x1.0000000000001p0;
        yd[i] = i & 2 ? av_int2double(UINT64_C(0xfff0000000000017) | ((i & 8) ? UINT64_C(1) << 51 : 0)) : -0x1.0000020000001p0;
    }
    const void *src = wide ? (const void *)xd : (const void *)x;
    void *dst = wide ? (void *)yd : (void *)y;
    size_t width = wide ? 8 : 4, size = 16 * width;
    uint8_t checked[sizeof(yd)];
    memcpy(checked, dst, size);
    if (wide)
        dsp->vector_dmac_scalar(yd, xd, av_int2float(gain), 16);
    else
        dsp->vector_fmac_scalar(y, x, av_int2float(gain), 16);
    assert(vive_amix_accumulate(src, size, checked, size, width, AV_HAVE_BIGENDIAN, gain, profile));
    assert(!memcmp(dst, checked, size));
}

int main(int argc, char **argv)
{
    if (argc > 1) {
        unsigned flags = av_get_cpu_flags();
        assert(av_parse_cpu_caps(&flags, argv[1]) == 0);
        av_force_cpu_flags(flags);
    }
    const AVFloatDSPContext split = {.vector_fmac_scalar = split32, .vector_dmac_scalar = split64};
    AVFloatDSPContext *native = avpriv_float_dsp_alloc(0);
    const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    fenv_t saved;
    fegetenv(&saved);
    for (int wide = 0; wide <= 1; ++wide) {
        uint64_t selected;
        assert(amix_mac_profile(native, wide, &selected));
        for (int path = 0; path < 2; ++path) {
            const AVFloatDSPContext *provider = path ? native : &split;
            for (unsigned m = 0; m < sizeof(modes) / sizeof(*modes); ++m) {
                fesetround(modes[m]);
                feclearexcept(FE_ALL_EXCEPT);
                feraiseexcept(FE_INVALID);
                uint64_t profile;
                assert(amix_mac_profile(provider, wide, &profile));
                assert((profile & 1) == (path ? selected & 1 : 0));
                assert(fegetround() == modes[m] && fetestexcept(FE_ALL_EXCEPT) == FE_INVALID);
                compare(provider, wide, profile, 0x3f800001);
                compare(provider, wide, profile, 0x7fc0002a);
                compare(provider, wide, profile, 0xff800033);
            }
        }
    }
    av_free(native);
    fesetenv(&saved);
}
