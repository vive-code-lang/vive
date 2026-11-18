#include "config.h"
#include "libavutil/avassert.h"
#include "libavutil/common.h"
#ifndef VIVE_MC_CHROMA_SAMPLER_ONLY
#include "h264_mc_chroma.h"
#endif

/* Describe only the support required by this phase. FFmpeg supplies the
 * allocation and a signed byte stride for both its reference and output. */
static void vive_mc_chroma(uint8_t *dst, const uint8_t *src, ptrdiff_t stride, int height,
                           int x, int y, unsigned width, unsigned depth, unsigned avg)
{
    if (height <= 0)
        return;
    const ptrdiff_t unit = 1 + (depth > 8);
    const ptrdiff_t dl = (height-1) * stride, sl = (height-1 + (y != 0)) * stride;
    const ptrdiff_t dlo = FFMIN(0, dl), slo = FFMIN(0, sl);
    const size_t dn = FFMAX(0, dl) - dlo + width*unit;
    const size_t sn = FFMAX(0, sl) - slo + (width + (x != 0))*unit;
    uint8_t *dp = dst + dlo;
    const uint8_t *sp = src + slo;
    uintptr_t da = (uintptr_t)dp, sa = (uintptr_t)sp;
    uint64_t out;
    /* Field pictures can share an allocation. Intersecting active envelopes
     * use a single mutable view and keep the FFmpeg scalar access order. */
    if (da <= sa ? sa-da < dn : da-sa < sn) {
        uintptr_t low = FFMIN(da, sa);
        size_t dbase = da-low, sbase = sa-low;
        uint8_t *base = da <= sa ? dp : (uint8_t *)sp;
        size_t n = FFMAX(dbase+dn, sbase+sn);
        av_assert0(vive_h264_mc_chroma_shared(base, n, sbase+(size_t)-slo, dbase+(size_t)-dlo,
                                             (uint64_t)stride, depth, width, height, x, y, avg, HAVE_BIGENDIAN, &out));
    } else {
        av_assert0(vive_h264_mc_chroma(sp, sn, dp, dn, (size_t)-slo, (size_t)-dlo, (uint64_t)stride,
                                      depth, width, height, x, y, avg, HAVE_BIGENDIAN, &out));
    }
}

#ifndef VIVE_MC_CHROMA_SAMPLER_ONLY
#define VIVE_MC(D,W,M)                                                              \
static void vive_mc_ ## D ## _ ## W ## _ ## M(uint8_t *dst,const uint8_t *src,      \
                                               ptrdiff_t stride,int h,int x,int y)    \
{ vive_mc_chroma(dst,src,stride,h,x,y,W,D,M); }
#define VIVE_MC_DEPTH(D) VIVE_MC(D,2,0) VIVE_MC(D,4,0) VIVE_MC(D,8,0) \
                         VIVE_MC(D,2,1) VIVE_MC(D,4,1) VIVE_MC(D,8,1)
#define CHROMA_DEPTHS(X) X(8) X(9) X(10) X(11) X(12) X(13) X(14) X(15) X(16)
CHROMA_DEPTHS(VIVE_MC_DEPTH)

static void vive_h264_mc_chroma_init(H264ChromaContext *c, int depth)
{
#define INSTALL(D) { { vive_mc_ ## D ## _8_0, vive_mc_ ## D ## _4_0, vive_mc_ ## D ## _2_0 }, \
                     { vive_mc_ ## D ## _8_1, vive_mc_ ## D ## _4_1, vive_mc_ ## D ## _2_1 } },
    static const H264ChromaContext callbacks[] = { CHROMA_DEPTHS(INSTALL) };
#undef INSTALL
    const int index = depth > 8 && depth <= 16 ? depth - 8 : 0;
    /* FFmpeg initializes the width-8, width-4 and width-2 slots. */
    for (int i = 0; i < 3; ++i) {
        c->put_h264_chroma_pixels_tab[i] = callbacks[index].put_h264_chroma_pixels_tab[i];
        c->avg_h264_chroma_pixels_tab[i] = callbacks[index].avg_h264_chroma_pixels_tab[i];
    }
}
#undef CHROMA_DEPTHS
#undef VIVE_MC_DEPTH
#undef VIVE_MC

#endif
