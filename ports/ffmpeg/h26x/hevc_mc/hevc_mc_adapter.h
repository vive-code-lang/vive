/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#ifdef VIVE_HEVC_MC_LOCAL
#include VIVE_HEVC_MC_LOCAL
#else
#include "hevc_mc.h"
#endif

/* A plane pointer is at the first displayed pixel, including for negative
 * strides. Expose the horizontal and vertical tap margins as part of its view. */
static void ff_vive_hevc_mc(uint8_t *dst, ptrdiff_t dstride, const uint8_t *src,
                            ptrdiff_t stride, const int16_t *ref, int w, int h,
                            int depth, int taps, int mx, int my, int mode,
                            int denom, int w0, int w1, int o0, int o1)
{
    uint8_t horizontal[(MAX_PB_SIZE + 7) * MAX_PB_SIZE * 2];
    uint8_t prediction[MAX_PB_SIZE * MAX_PB_SIZE * 4];
    int unit = 1 + (depth > 8), extra_x = mx ? taps - 1 : 0, extra_y = my ? taps - 1 : 0;
    size_t src_pitch = stride < 0 ? -stride : stride;
    size_t src_tail = (h - 1 + extra_y) * src_pitch;
    size_t src_origin = stride < 0 ? src_tail : 0;
    size_t dst_pitch = dstride < 0 ? -dstride : dstride;
    size_t dst_tail = (h - 1) * dst_pitch;
    size_t dst_origin = dstride < 0 ? dst_tail : 0;
    size_t psize = (size_t)w * h * 4;
    size_t hsize = mx && my ? (size_t)w * (h + extra_y) * 2 : 0;
    size_t rsize = ref ? ((h - 1) * MAX_PB_SIZE + w) * sizeof(*ref) : 0;
    const uint8_t *first = src - (extra_x / 2) * unit - (extra_y / 2) * stride;
    av_assert0(vive_hevc_predict(first - src_origin, src_tail + (w + extra_x) * unit,
               horizontal, hsize, prediction, psize, src_origin, stride, w, h, depth,
               HAVE_BIGENDIAN, taps, mx, my));
    av_assert0(vive_hevc_compose(prediction, psize, (const uint8_t *)ref, rsize,
               dst - dst_origin, dst_tail + w * (mode ? unit : 2), dst_origin, dstride,
               w, h, depth, HAVE_BIGENDIAN, mode, denom, w0, w1, o0, o1));
}

/* HEVCDSPContext uses five public signatures for the same filters. A slot's
 * axis flags determine which supplied fractions it observes. */
#define VIVE_MC_CALL(D,T,X,Y) w, h, D, T, X ? mx : 0, Y ? my : 0
#define VIVE_MC_AXIS(D,T,X,Y)                                                 \
static void mc_##D##_##T##_##X##Y(int16_t *d, const uint8_t *s, ptrdiff_t ss,   \
                                   int h, intptr_t mx, intptr_t my, int w)     \
{ ff_vive_hevc_mc((uint8_t *)d, MAX_PB_SIZE * 2, s, ss, NULL,                \
                  VIVE_MC_CALL(D,T,X,Y), 0, 0, 0, 0, 0, 0); }                \
static void uni_##D##_##T##_##X##Y(uint8_t *d, ptrdiff_t ds, const uint8_t *s, \
            ptrdiff_t ss, int h, intptr_t mx, intptr_t my, int w)              \
{ ff_vive_hevc_mc(d, ds, s, ss, NULL, VIVE_MC_CALL(D,T,X,Y), 1, 0, 0, 0, 0, 0); } \
static void uni_w_##D##_##T##_##X##Y(uint8_t *d, ptrdiff_t ds, const uint8_t *s, \
            ptrdiff_t ss, int h, int denom, int weight, int off,               \
            intptr_t mx, intptr_t my, int w)                                  \
{ ff_vive_hevc_mc(d, ds, s, ss, NULL, VIVE_MC_CALL(D,T,X,Y), 2, denom, 0, weight, 0, off); } \
static void bi_##D##_##T##_##X##Y(uint8_t *d, ptrdiff_t ds, const uint8_t *s, \
            ptrdiff_t ss, const int16_t *r, int h, intptr_t mx, intptr_t my, int w) \
{ ff_vive_hevc_mc(d, ds, s, ss, r, VIVE_MC_CALL(D,T,X,Y), 3, 0, 0, 0, 0, 0); } \
static void bi_w_##D##_##T##_##X##Y(uint8_t *d, ptrdiff_t ds, const uint8_t *s, \
            ptrdiff_t ss, const int16_t *r, int h, int denom, int w0, int w1, \
            int o0, int o1, intptr_t mx, intptr_t my, int w)                   \
{ ff_vive_hevc_mc(d, ds, s, ss, r, VIVE_MC_CALL(D,T,X,Y), 4, denom, w0, w1, o0, o1); }

#define VIVE_MC_TAPS(D,T) \
    VIVE_MC_AXIS(D,T,0,0) VIVE_MC_AXIS(D,T,1,0) VIVE_MC_AXIS(D,T,0,1) VIVE_MC_AXIS(D,T,1,1)
#define VIVE_MC_DEPTH(D) VIVE_MC_TAPS(D,4) VIVE_MC_TAPS(D,8)
VIVE_MC_DEPTH(8)
VIVE_MC_DEPTH(9)
VIVE_MC_DEPTH(10)
VIVE_MC_DEPTH(12)

#define VIVE_MC_BIND(D,P,T,X,Y) do {                                         \
    dsp->put_hevc_##P[i][Y][X] = mc_##D##_##T##_##X##Y;                      \
    dsp->put_hevc_##P##_uni[i][Y][X] = uni_##D##_##T##_##X##Y;               \
    dsp->put_hevc_##P##_uni_w[i][Y][X] = uni_w_##D##_##T##_##X##Y;           \
    dsp->put_hevc_##P##_bi[i][Y][X] = bi_##D##_##T##_##X##Y;                 \
    dsp->put_hevc_##P##_bi_w[i][Y][X] = bi_w_##D##_##T##_##X##Y;             \
} while (0)
#define VIVE_MC_BIND_TAPS(D,P,T) VIVE_MC_BIND(D,P,T,0,0); VIVE_MC_BIND(D,P,T,1,0); \
                                VIVE_MC_BIND(D,P,T,0,1); VIVE_MC_BIND(D,P,T,1,1);
#define VIVE_MC_BIND_DEPTH(D) VIVE_MC_BIND_TAPS(D,epel,4) VIVE_MC_BIND_TAPS(D,qpel,8)

static void ff_vive_hevc_mc_init(HEVCDSPContext *dsp, int depth)
{
    for (int i = 0; i < 10; i++) {
        switch (depth) {
        case 9: VIVE_MC_BIND_DEPTH(9) break;
        case 10: VIVE_MC_BIND_DEPTH(10) break;
        case 12: VIVE_MC_BIND_DEPTH(12) break;
        default: VIVE_MC_BIND_DEPTH(8) break;
        }
    }
}
#undef VIVE_MC_BIND_DEPTH
#undef VIVE_MC_BIND_TAPS
#undef VIVE_MC_BIND
#undef VIVE_MC_DEPTH
#undef VIVE_MC_TAPS
#undef VIVE_MC_AXIS
#undef VIVE_MC_CALL
