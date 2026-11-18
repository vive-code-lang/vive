/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include "libavcodec/snow.h"
#include "libavutil/avassert.h"
#ifdef VIVE_SNOW_MOTION_LOCAL
#include VIVE_SNOW_MOTION_LOCAL
#else
#include "snow_motion.h"
#endif

/* FFmpeg passes the first logical row of a signed-stride plane. The worker
 * borrows the complete rectangle starting at its lowest address. */
static void ff_vive_snow_mc(const Plane *plane, uint8_t *dst, const uint8_t *src,
                            ptrdiff_t stride, int w, int h, int dx, int dy)
{
    uint8_t work[3 * 32 * (32 + 7) + 32 * (33 + 32)];
    const ptrdiff_t sl = (h + 6) * stride, dl = (h - 1) * stride;
    const ptrdiff_t so = FFMIN(0, sl), target = FFMIN(0, dl);
    const int8_t *coeff = plane ? plane->hcoeff : (const int8_t[4]){0};
    const uint8_t *input = src + so;
    uint8_t *output = dst + target;
    size_t sn = FFMAX(0, sl) - so + w + 7, dn = FFMAX(0, dl) - target + w;
    uintptr_t sa = (uintptr_t)input, da = (uintptr_t)output;
    size_t read_at = -so, write_at = -target;
    /* Snow can put the edge copy and destination side by side in one plane. */
    if (sa <= da ? da - sa < sn : sa - da < dn) {
        uintptr_t base = FFMIN(sa, da);
        dn = FFMAX(sa + sn, da + dn) - base;
        read_at += sa - base;
        write_at += da - base;
        input = NULL;
        sn = 0;
        output = (uint8_t *)base;
    }
    av_assert0(vive_snow_fractional(input, sn, output, dn, work, sizeof(work), read_at, write_at,
                                    stride, w, h, dx, dy, !plane || plane->fast_mc,
                                    !plane || plane->diag_mc, coeff[0], coeff[1], coeff[2], coeff[3]));
}

typedef struct FFViveSnowBlock {
    SnowContext *s;
    const BlockNode *block;
    uint8_t *dst, *tmp;
    const uint8_t *src;
    ptrdiff_t stride;
    int plane, width, height;
} FFViveSnowBlock;

bool ff_vive_snow_reference(uint64_t job, uint64_t lx, uint64_t ly, uint64_t w, uint64_t h,
                            uint64_t pw, uint64_t ph, uint64_t edge)
{
    FFViveSnowBlock *b = (FFViveSnowBlock *)(uintptr_t)job;
    int x = (int32_t)lx, y = (int32_t)ly;
    b->src = b->s->last_picture[b->block->ref]->data[b->plane] + x + y * b->stride;
    if (edge) {
        b->s->vdsp.emulated_edge_mc(b->tmp + MB_SIZE, b->src, b->stride, b->stride,
                                   w + HTAPS_MAX - 1, h + HTAPS_MAX - 1, x, y, pw, ph);
        b->src = b->tmp + MB_SIZE;
    }
    return true;
}

bool ff_vive_snow_fraction(uint64_t job, uint64_t dx, uint64_t dy)
{
    FFViveSnowBlock *b = (FFViveSnowBlock *)(uintptr_t)job;
    ff_vive_snow_mc(&b->s->plane[b->plane], b->dst, b->src, b->stride, b->width, b->height, dx, dy);
    return true;
}

bool ff_vive_snow_tile(uint64_t job, uint64_t table, uint64_t phase, uint64_t x, uint64_t y)
{
    FFViveSnowBlock *b = (FFViveSnowBlock *)(uintptr_t)job;
    ptrdiff_t offset = x + (ptrdiff_t)y * b->stride;
    b->s->put_snow_qpel_pixels_tab[table][phase](b->dst + offset,
        b->src + offset + 3 + 3 * b->stride, b->stride);
    return true;
}

static void ff_vive_snow_predict(SnowContext *s, uint8_t *dst, uint8_t *tmp, ptrdiff_t stride,
                                 int x, int y, int w, int h, const BlockNode *block,
                                 int plane, int pw, int ph)
{
    FFViveSnowBlock b = {s, block, dst, tmp, NULL, stride, plane, w, h};
    ptrdiff_t last = (h - 1) * stride, first = FFMIN(0, last);
    av_assert0(vive_snow_predict((uintptr_t)&b, dst + first, FFMAX(0, last) - first + w,
                                -first, stride, x, y, w, h, block->type & BLOCK_INTRA, block->color[plane],
                                plane, s->chroma_h_shift, s->mv_scale, block->mx, block->my,
                                pw, ph, s->plane[plane].fast_mc));
}

typedef struct FFViveSnowOverlap {
    const uint8_t *weights;
    uint8_t **blocks;
    slice_buffer *slices;
    uint8_t *dst;
    int width, weight_stride, x, y, stride, add;
} FFViveSnowOverlap;

bool ff_vive_snow_overlap_line(uint64_t job, uint64_t y)
{
    FFViveSnowOverlap *b = (FFViveSnowOverlap *)(uintptr_t)job;
    ptrdiff_t pos = (ptrdiff_t)y * b->stride;
    size_t w = b->width, fields = (b->weight_stride >> 1) * (b->weight_stride + 1);
    IDWTELEM *residual = slice_buffer_get_line(b->slices, b->y + (int)y) + b->x;
    return vive_snow_blend_row(b->weights + y * b->weight_stride, fields + w,
        b->blocks[0] + pos, w, b->blocks[1] + pos, w, b->blocks[2] + pos, w, b->blocks[3] + pos, w,
        (uint8_t *)residual, w * sizeof(*residual), b->add ? b->dst + pos : NULL, b->add ? w : 0,
        w, b->weight_stride, b->add, HAVE_BIGENDIAN);
}

static void ff_vive_snow_add(const uint8_t *weights, int os, uint8_t **blocks, int w, int h,
                             int x, int y, int stride, slice_buffer *slices, int add, uint8_t *dst)
{
    FFViveSnowOverlap b = {weights, blocks, slices, dst, w, os, x, y, stride, add};
    av_assert0(vive_snow_overlap((uintptr_t)&b, h));
}

#include "picture_adapter.h"
