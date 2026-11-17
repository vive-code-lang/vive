/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#ifdef VIVE_HEVC_MC_LOCAL
#include VIVE_HEVC_MC_LOCAL
#else
#include "hevc_mc.h"
#endif

/* Source and destination may overlap. The Surface worker invokes this binding
 * after its last source read to acquire the destination borrow for composition. */
typedef struct FFViveMotionTarget {
    uint8_t *dst;
    const int16_t *ref;
    uint64_t origin, size, ref_size;
    ptrdiff_t stride;
    int w, h, depth, mode, denom, w0, w1, o0, o1;
} FFViveMotionTarget;

bool ff_vive_hevc_finish_motion(uint64_t job, const uint8_t *prediction, size_t size)
{
    const FFViveMotionTarget *t = (const FFViveMotionTarget *)(uintptr_t)job;
    return vive_hevc_compose(prediction, size, (const uint8_t *)t->ref, t->ref_size,
        t->dst - t->origin, t->size, t->origin, t->stride, t->w, t->h, t->depth,
        HAVE_BIGENDIAN, t->mode, t->denom, t->w0, t->w1, t->o0, t->o1);
}

static void ff_vive_hevc_mc(uint8_t *dst, ptrdiff_t dstride, const uint8_t *src,
                            ptrdiff_t stride, const int16_t *ref, int w, int h,
                            int depth, int taps, int mx, int my, int mode,
                            int denom, int w0, int w1, int o0, int o1)
{
    uint8_t horizontal[(MAX_PB_SIZE + 7) * MAX_PB_SIZE * 2];
    uint8_t prediction[MAX_PB_SIZE * MAX_PB_SIZE * 4];
    FFViveMotionTarget target = { .dst=dst, .ref=ref, .stride=dstride, .w=w, .h=h, .depth=depth,
                                  .mode=mode, .denom=denom, .w0=w0, .w1=w1, .o0=o0, .o1=o1 };
    uint64_t back, src_size, first;
    av_assert0(vive_hevc_motion_windows(stride, dstride, w, h, depth, taps, mx, my, mode,
               &back, &src_size, &first, &target.origin, &target.size, &target.ref_size));
    av_assert0(vive_hevc_motion_block((uintptr_t)&target, src - back, src_size,
               horizontal, sizeof(horizontal), prediction, sizeof(prediction),
               first, stride, w, h, depth, HAVE_BIGENDIAN, taps, mx, my));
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
