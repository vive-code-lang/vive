/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale.h>
#include <swscale_horizontal_dispatch.h>
#if defined(CONFIG_LIBVIVE_SWS_STARTUP) && CONFIG_LIBVIVE_SWS_STARTUP
#include <vive_sws_startup.h>
#endif

/* Libswscale can invoke a byte-row callback without a context. The source
 * then contains the filter's addressed tap windows. A configured filter has
 * an explicit source width, with zero coefficients beyond its right edge. */
static size_t vive_hscale_source(const SwsInternal *c, const int32_t *pos, int samples, int taps)
{
    if (c) {
        if (pos == c->hChrFilterPos) return c->chrSrcW;
        if (pos == c->hLumFilterPos) return c->opts.src_w;
    }
    size_t end = 0;
    for (int x = 0; x < samples; x++)
        end = FFMAX(end, (size_t)pos[x] + taps);
    return end;
}

static void vive_hscale(SwsInternal *c, int16_t *dst, int w, const uint8_t *src,
                        const int16_t *filter, const int32_t *pos, int taps, int bytes, int result,
                        enum ViveHorizontalProfile profile)
{
    int depth = 8, rgb = 0, floating = 0, group = 1, encoding = 0, saturate = 0;
    if (bytes == 2) {
        const AVPixFmtDescriptor *fmt = av_pix_fmt_desc_get(c->opts.src_format);
        depth = fmt->comp[0].depth;
        rgb = isAnyRGB(c->opts.src_format) || c->opts.src_format == AV_PIX_FMT_PAL8;
        floating = !!(fmt->flags & AV_PIX_FMT_FLAG_FLOAT);
    }
    if (profile == VIVE_HORIZONTAL_ARM32) {
        group = 2;
        saturate = 1;
    } else if (profile == VIVE_HORIZONTAL_NEON) {
        group = taps == 4 ? 1 : 4;
        saturate = bytes == 1 && result == 15;
    } else if (profile == VIVE_HORIZONTAL_SSE || profile == VIVE_HORIZONTAL_AVX2) {
        group = profile == VIVE_HORIZONTAL_AVX2 || taps == 4 || taps == 8 ? 4 : 2;
        if (bytes == 2)
            encoding = c->srcBpc == 16 && !(rgb && depth < 16) ? 2 : 1;
        saturate = result == 15;
    }
    int samples = FFALIGN(w, group);
    if (profile == VIVE_HORIZONTAL_LSX && c && (pos == c->hLumFilterPos || pos == c->hChrFilterPos)) {
        /* LSX starts with a group even on a short row. initFilter installs
         * three extra coefficient/position rows for the vector tail. */
        int first = taps == 4 || taps == 8 ? 8 : taps > 8 ? 4 : 1;
        samples += FFMIN(3, FFMAX(first - w, 0));
    }
    int gather_tail = profile == VIVE_HORIZONTAL_AVX2 && taps > 4 && samples > w;
    size_t source_size = vive_hscale_source(c, pos, samples, taps) * bytes + (gather_tail ? 16 : 0);
    av_assert0(vive_sws_horizontal(src, source_size,
                                  (const uint8_t *)filter, (size_t)samples * taps * sizeof(*filter),
                                  (const uint8_t *)pos, (size_t)samples * sizeof(*pos),
                                  (uint8_t *)dst, (size_t)samples * (result == 15 ? 2 : 4),
                                  samples, taps, bytes, result, depth, rgb, floating, AV_HAVE_BIGENDIAN,
                                  encoding, saturate, gather_tail ? w : samples));
}

#define VIVE_HSCALE(tag, bytes, bits, profile) \
static void tag##_##bytes##_##bits(SwsInternal *c, int16_t *dst, int w, const uint8_t *src, \
                                   const int16_t *filter, const int32_t *pos, int taps) \
{ vive_hscale(c, dst, w, src, filter, pos, taps, bytes, bits, profile); }
#define VIVE_HSCALE_SHAPES(tag, profile) \
    VIVE_HSCALE(tag, 1, 15, profile) VIVE_HSCALE(tag, 1, 19, profile) \
    VIVE_HSCALE(tag, 2, 15, profile) VIVE_HSCALE(tag, 2, 19, profile)
VIVE_HSCALE_SHAPES(vive_portable, VIVE_HORIZONTAL_PORTABLE)
VIVE_HSCALE_SHAPES(vive_neon, VIVE_HORIZONTAL_NEON)
VIVE_HSCALE_SHAPES(vive_sse, VIVE_HORIZONTAL_SSE)
VIVE_HSCALE_SHAPES(vive_avx2, VIVE_HORIZONTAL_AVX2)
VIVE_HSCALE_SHAPES(vive_arm32, VIVE_HORIZONTAL_ARM32)
VIVE_HSCALE_SHAPES(vive_lsx, VIVE_HORIZONTAL_LSX)
#undef VIVE_HSCALE_SHAPES
#undef VIVE_HSCALE

static ViveHorizontalFn ff_vive_sws_horizontal_family(enum ViveHorizontalProfile profile, unsigned family)
{
#define VIVE_SHAPES(tag) {tag##_1_15, tag##_1_19, tag##_2_15, tag##_2_19}
    static const ViveHorizontalFn rows[][4] = {
        VIVE_SHAPES(vive_portable), VIVE_SHAPES(vive_neon), VIVE_SHAPES(vive_sse), VIVE_SHAPES(vive_avx2),
        VIVE_SHAPES(vive_arm32), VIVE_SHAPES(vive_lsx)
    };
#undef VIVE_SHAPES
    return rows[profile][family];
}

void ff_vive_sws_select_horizontal(SwsInternal *c, ViveHorizontalFn *slot,
                                  enum ViveHorizontalProfile profile)
{
#if defined(CONFIG_LIBVIVE_SWS_STARTUP) && CONFIG_LIBVIVE_SWS_STARTUP
    uint64_t family;
    av_assert0(vive_sws_start_horizontal(c->srcBpc, c->dstBpc, &family));
#else
    unsigned family = 2 * (c->srcBpc != 8) + (c->dstBpc > 14);
#endif
    *slot = ff_vive_sws_horizontal_family(profile, family);
}
