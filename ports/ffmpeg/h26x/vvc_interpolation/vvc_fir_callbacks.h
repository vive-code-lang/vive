/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vvc_interpolation_adapter.h>

#define VVC_FIR_CALLBACKS(NAME, TAPS, MX, MY)                                                          \
static void FUNC(fir_put_##NAME)(int16_t *dst, const uint8_t *src, ptrdiff_t ss, int h,                 \
                                 const int8_t *hf, const int8_t *vf, int w)                              \
{ ff_vvc_fir((uint8_t *)dst, MAX_PB_SIZE * 2, src, ss, h, w, BIT_DEPTH, TAPS, MX, MY, hf, vf, 0, 0, 0, 0); } \
static void FUNC(fir_uni_##NAME)(uint8_t *dst, ptrdiff_t ds, const uint8_t *src, ptrdiff_t ss, int h,   \
                                 const int8_t *hf, const int8_t *vf, int w)                              \
{ ff_vvc_fir(dst, ds, src, ss, h, w, BIT_DEPTH, TAPS, MX, MY, hf, vf, 1, 0, 0, 0); }                  \
static void FUNC(fir_weighted_##NAME)(uint8_t *dst, ptrdiff_t ds, const uint8_t *src, ptrdiff_t ss,     \
                                      int h, int denom, int weight, int offset,                         \
                                      const int8_t *hf, const int8_t *vf, int w)                         \
{ ff_vvc_fir(dst, ds, src, ss, h, w, BIT_DEPTH, TAPS, MX, MY, hf, vf, 2, denom, weight, offset); }
#define VVC_FIR_AXES(OP)      \
    OP(luma_copy,   8, 0, 0)  \
    OP(luma_h,      8, 1, 0)  \
    OP(luma_v,      8, 0, 1)  \
    OP(luma_hv,     8, 1, 1)  \
    OP(chroma_copy, 4, 0, 0)  \
    OP(chroma_h,    4, 1, 0)  \
    OP(chroma_v,    4, 0, 1)  \
    OP(chroma_hv,   4, 1, 1)
VVC_FIR_AXES(VVC_FIR_CALLBACKS)

static void FUNC(vvc_fir_install)(VVCInterDSPContext *inter)
{
    for (int i = 0; i < FF_ARRAY_ELEMS(inter->put[0]); i++) {
#define VVC_FIR_INSTALL(NAME, TAPS, MX, MY)                         \
        inter->put[TAPS == 4][i][MY][MX] = FUNC(fir_put_##NAME);     \
        inter->put_uni[TAPS == 4][i][MY][MX] = FUNC(fir_uni_##NAME); \
        inter->put_uni_w[TAPS == 4][i][MY][MX] = FUNC(fir_weighted_##NAME);
        VVC_FIR_AXES(VVC_FIR_INSTALL)
#undef VVC_FIR_INSTALL
    }
}
#undef VVC_FIR_AXES
#undef VVC_FIR_CALLBACKS

#if BIT_DEPTH == 12
#include <vvc_fir_platform.h>
#endif
