/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_fast.h>
#if HAVE_MMXEXT_INLINE
#include <swscale_avframe_span.h>
#endif

static void vive_fast_line(int16_t *dst, int out, const uint8_t *src, int in, int inc, int chroma)
{
    /* AVFrame's data contract reserves 16 extra readable bytes for swscale.
     * A wrapped cursor can make a final interpolated sample use this padding. */
    av_assert0(vive_sws_fast_bilinear(src, (size_t)in + 16, (uint8_t *)dst, (size_t)out * sizeof(*dst),
                                      in, (uint32_t)inc, chroma, AV_HAVE_BIGENDIAN));
}

void ff_hyscale_fast_c(SwsInternal *c, int16_t *dst, int out, const uint8_t *src, int in, int inc)
{
    vive_fast_line(dst, out, src, in, inc, 0);
}

void ff_hcscale_fast_c(SwsInternal *c, int16_t *dst1, int16_t *dst2, int out,
                       const uint8_t *src1, const uint8_t *src2, int in, int inc)
{
    vive_fast_line(dst1, out, src1, in, inc, 1);
    vive_fast_line(dst2, out, src2, in, inc, 1);
}

#if HAVE_MMXEXT_INLINE
static void vive_segmented(SwsInternal *c, int plane, int16_t *dst, int out,
                           const uint8_t *src, int in, int inc, int parts)
{
    if (!out) return;
    /* Each segment restarts its phase and reads both taps. Use the supplied
     * AVBufferRef when those taps extend beyond the raw API's 16-byte pad. */
    uint32_t span = (uint32_t)out / parts;
    uint32_t advance = (span * (uint32_t)inc) >> 16;
    uint64_t phase = (uint64_t)(span - 1) * (uint32_t)inc;
    size_t needed = (size_t)(parts - 1) * advance + FFMIN(phase >> 16, UINT16_MAX) + 2;
    VivePlaneSpan view = vive_frame_plane_span(ff_vive_sws_frame(c, 0), plane, src,
                                               (VivePlaneSpan){0, (size_t)in + 16},
                                               (VivePlaneSpan){0, FFMAX((size_t)in, needed)});
    av_assert0(vive_sws_fast_segments(src, view.len, (uint8_t *)dst, (size_t)out * sizeof(*dst),
                                      in, (uint32_t)inc, parts, AV_HAVE_BIGENDIAN));
}
void ff_vive_sws_segmented_luma(SwsInternal *c, int16_t *dst, int out,
                                const uint8_t *src, int in, int inc)
{
    vive_segmented(c, 0, dst, out, src, in, inc, 8);
}
void ff_vive_sws_segmented_chroma(SwsInternal *c, int16_t *dst1, int16_t *dst2, int out,
                                  const uint8_t *src1, const uint8_t *src2, int in, int inc)
{
    vive_segmented(c, 1, dst1, out, src1, in, inc, 4);
    vive_segmented(c, 2, dst2, out, src2, in, inc, 4);
}
#endif
