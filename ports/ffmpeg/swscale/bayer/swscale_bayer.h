/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_bayer.h>
#include <swscale_plane_span.h>
#include <overlap_view.h>

typedef struct ViveBayerSlice {
    const uint8_t *src;
    uint8_t *const *dst;
    const int *ds;
    VivePlaneSpan span;
    int pitch, start, unit, big, red, output;
} ViveBayerSlice;

static int vive_bayer_red_site(enum AVPixelFormat fmt)
{
    switch (fmt) {
#define SITE(order, index) case AV_PIX_FMT_BAYER_##order##8: \
                           case AV_PIX_FMT_BAYER_##order##16BE: \
                           case AV_PIX_FMT_BAYER_##order##16LE: return index
    SITE(RGGB, 0);
    SITE(GRBG, 1);
    SITE(GBRG, 2);
    SITE(BGGR, 3);
#undef SITE
    default: return -1;
    }
}

bool ff_vive_sws_bayer_load(uint64_t job, uint64_t row, uint64_t x, uint64_t reverse,
                            uint64_t interior, uint64_t *a, uint64_t *b, uint64_t *c, uint64_t *d)
{
    const ViveBayerSlice *s = (void *)(uintptr_t)job;
    ptrdiff_t offset = (ptrdiff_t)row * s->pitch + (ptrdiff_t)x * s->unit - s->span.low;
    ptrdiff_t pitch = reverse ? -(ptrdiff_t)s->pitch : s->pitch;
    return vive_sws_bayer_tile(s->src + s->span.low, s->span.len, offset, pitch,
                               s->unit, s->big, s->red, interior, a, b, c, d);
}

/* Surface serializes one RGB24, RGB48 or luma sample into each word.
 * Write only the live columns of a partial final tile. */
static void vive_bayer_store(uint8_t *dst, int size, int count, uint64_t a, uint64_t b)
{
    a = av_le2ne64(a);
    memcpy(dst, &a, size);
    if (count == 2) {
        b = av_le2ne64(b);
        memcpy(dst + size, &b, size);
    }
}

bool ff_vive_sws_bayer_publish(uint64_t job, uint64_t row, uint64_t x, uint64_t reverse,
                               uint64_t count, uint64_t p0, uint64_t p1, uint64_t p2,
                               uint64_t p3, uint64_t u, uint64_t v)
{
    const ViveBayerSlice *s = (void *)(uintptr_t)job;
    ptrdiff_t y = s->start + (ptrdiff_t)row;
    uint8_t *top = s->dst[0] + y * s->ds[0] + x * s->output;
    ptrdiff_t pitch = reverse ? -(ptrdiff_t)s->ds[0] : s->ds[0];
    vive_bayer_store(top, s->output, count, p0, p1);
    vive_bayer_store(top + pitch, s->output, count, p2, p3);
    if (s->output == 1) {
        /* The caller lends two independent chroma planes. Their pitches can
         * differ in both sign and magnitude. */
        ptrdiff_t up = (ptrdiff_t)s->start * s->ds[1] / 2 + (ptrdiff_t)(row >> 1) * s->ds[1];
        ptrdiff_t vp = (ptrdiff_t)s->start * s->ds[2] / 2 + (ptrdiff_t)(row >> 1) * s->ds[2];
        s->dst[2][vp + (ptrdiff_t)(x >> 1)] = v;
        s->dst[1][up + (ptrdiff_t)(x >> 1)] = u;
    }
    return true;
}

bool ff_vive_sws_bayer_channel(uint64_t job, uint64_t row, uint64_t x, uint64_t reverse,
                               uint64_t count, uint64_t channel, uint64_t mask, uint64_t value)
{
    const ViveBayerSlice *s = (void *)(uintptr_t)job;
    ptrdiff_t y = s->start + (ptrdiff_t)row;
    ptrdiff_t pitch = reverse ? -(ptrdiff_t)s->ds[0] : s->ds[0];
    const int unit = s->output / 3;
    uint8_t *base = s->dst[0] + y * s->ds[0] + x * s->output + unit * channel;
    value = av_le2ne64(value);
    for (unsigned i = 0; i < 4; i++)
        if ((mask & (1U << i)) && (i & 1) < count)
            memcpy(base + (ptrdiff_t)(i >> 1) * pitch + (i & 1) * s->output, &value, unit);
    return true;
}

static int vive_bayer_frame(SwsInternal *c, const uint8_t *const src[], const int ss[],
                            int start, int rows, uint8_t *const dst[], const int ds[], int output)
{
    const AVPixFmtDescriptor *f = av_pix_fmt_desc_get(c->opts.src_format);
    int red = vive_bayer_red_site(c->opts.src_format);
    if (red < 0) return 0;
    int unit = f->comp[0].step, width = c->opts.src_w;
    /* The last tile of an odd-width Bayer row reads one additional sample
     * from the input padding, including when only its first pixel is stored. */
    size_t active = ((size_t)width + (width & 1)) * unit;
    ViveBayerSlice slice = {src[0], dst, ds, vive_plane_span(rows, ss[0], active),
                            ss[0], start, unit, !!(f->flags & AV_PIX_FMT_FLAG_BE), red, output};
    int shared = 0;
    if (output != 1) {
        VivePlaneSpan dest = vive_plane_span(rows, ds[0], (size_t)width * output);
        FFViveOverlapView overlap = ff_vive_overlap_view(src[0] + slice.span.low, slice.span.len,
                        dst[0] + (ptrdiff_t)start * ds[0] + dest.low, dest.len);
        shared = !!overlap.shared;
    }
    const uint8_t *matrix = (const uint8_t *)c->input_rgb2yuv_table;
    av_assert0(vive_sws_bayer_run((uintptr_t)&slice, matrix, 9 * sizeof(int32_t), width, rows,
                                  output, unit == 2 ? 8 : 0, AV_HAVE_BIGENDIAN, red, shared));
    return rows;
}

#define BAYER_WRAPPER(name, bytes) \
static int bayer_to_##name##_wrapper(SwsInternal *c, const uint8_t *const src[], const int ss[], \
                                      int y, int h, uint8_t *const dst[], const int ds[]) \
{ return vive_bayer_frame(c, src, ss, y, h, dst, ds, bytes); }
BAYER_WRAPPER(rgb24, 3)
BAYER_WRAPPER(rgb48, 6)
BAYER_WRAPPER(yv12, 1)
#undef BAYER_WRAPPER
