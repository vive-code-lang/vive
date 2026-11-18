/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_HPEL_LOCAL
#include VIVE_HPEL_LOCAL
#else
#include "hpel_vive.h"
#endif
#include <string.h>
#include "libavutil/avassert.h"

static inline void vive_halfpel(uint8_t *dest, const uint8_t *source, ptrdiff_t stride, int h,
                                 int width, int phase, int rounding, int blend)
{
    const int dx = phase & 1, dy = phase >> 1;
    const ptrdiff_t s_last = (h - 1 + dy) * stride, d_last = (h - 1) * stride;
    const ptrdiff_t s_first = FFMIN(0, s_last), d_first = FFMIN(0, d_last);
    size_t sn = FFMAX(0, s_last) - s_first + width + dx;
    size_t dn = FFMAX(0, d_last) - d_first + width;
    uintptr_t sa = (uintptr_t)(source + s_first), da = (uintptr_t)(dest + d_first);

    /* Field pictures and intra-frame prediction share a backing plane. */
    if (sa < da ? da - sa < sn : sa - da < dn) {
        uintptr_t low = FFMIN(sa, da);
        size_t len = FFMAX(sa - low + sn, da - low + dn);
        av_assert0(vive_hpel_predict_shared((uint8_t *)low, len, (uintptr_t)source - low,
                                           (uintptr_t)dest - low, stride, width, h, dx, dy, rounding, blend));
    } else {
        av_assert0(vive_hpel_predict(source + s_first, sn, dest + d_first, dn,
                                    -s_first, -d_first, stride, width, h, dx, dy, rounding, blend));
    }
}

#define HPEL_CALLBACK(name, width, phase, rnd, avg)                                   \
    static void name##width##_##phase(uint8_t *d, const uint8_t *s, ptrdiff_t stride, int h) \
    { vive_halfpel(d, s, stride, h, width, phase, rnd, avg); }
#define HPEL_WIDTH(name, width, rnd, avg) \
    HPEL_CALLBACK(name, width, 0, rnd, avg) HPEL_CALLBACK(name, width, 1, rnd, avg) \
    HPEL_CALLBACK(name, width, 2, rnd, avg) HPEL_CALLBACK(name, width, 3, rnd, avg)
#if ARCH_X86 && HAVE_MMXEXT_EXTERNAL
#include "libavcodec/avcodec.h"

#include "libavutil/x86/cpu.h"
HPEL_CALLBACK(vpb, 8, 1, 2, 0)
HPEL_CALLBACK(vpb, 8, 2, 2, 0)
#endif
#define HPEL_ROW(name, width) { name##width##_0, name##width##_1, name##width##_2, name##width##_3 }

HPEL_WIDTH(vp, 16, 1, 0) HPEL_WIDTH(vp, 8, 1, 0) HPEL_WIDTH(vp, 4, 1, 0) HPEL_WIDTH(vp, 2, 1, 0)
HPEL_WIDTH(va, 16, 1, 1) HPEL_WIDTH(va, 8, 1, 1) HPEL_WIDTH(va, 4, 1, 1)
HPEL_CALLBACK(va, 2, 0, 1, 1) HPEL_CALLBACK(va, 2, 1, 1, 1) HPEL_CALLBACK(va, 2, 2, 1, 1)
HPEL_WIDTH(vpn, 16, 0, 0) HPEL_WIDTH(vpn, 8, 0, 0) HPEL_WIDTH(van, 16, 0, 1)

static av_cold void vive_hpeldsp_portable(HpelDSPContext *c, int flags)
{
    static const op_pixels_func put[][4] = { HPEL_ROW(vp,16), HPEL_ROW(vp,8), HPEL_ROW(vp,4), HPEL_ROW(vp,2) };
    /* FFmpeg's two-wide diagonal averaging slot writes its prediction directly. */
    static const op_pixels_func avg[][4] = { HPEL_ROW(va,16), HPEL_ROW(va,8), HPEL_ROW(va,4),
                                              { va2_0, va2_1, va2_2, vp2_3 } };
    static const op_pixels_func no_round[][4] = { HPEL_ROW(vpn,16), HPEL_ROW(vpn,8) };
    static const op_pixels_func avg_no_round[] = HPEL_ROW(van,16);
    memcpy(c->put_pixels_tab, put, sizeof(put));
    memcpy(c->avg_pixels_tab, avg, sizeof(avg));
    memcpy(c->put_no_rnd_pixels_tab, no_round, sizeof(no_round));
    memcpy(c->avg_no_rnd_pixels_tab, avg_no_round, sizeof(avg_no_round));
#if ARCH_X86 && HAVE_MMXEXT_EXTERNAL
    if (!(flags & AV_CODEC_FLAG_BITEXACT) && EXTERNAL_MMXEXT(av_get_cpu_flags())) {
        c->put_no_rnd_pixels_tab[1][1] = vpb8_1;
        c->put_no_rnd_pixels_tab[1][2] = vpb8_2;
    }
#endif
}
#undef HPEL_ROW
#undef HPEL_WIDTH
#undef HPEL_CALLBACK
