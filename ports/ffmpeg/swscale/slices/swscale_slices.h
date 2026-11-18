/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_sws_slices.h>

static int sws_rotate_windows(SwsSlice *s, int luma, int chroma)
{
    for (int i = 0; i < 4; i++) {
        SwsPlane *p = &s->plane[i];
        uint64_t first, count;
        int requested = i == 1 || i == 2 ? chroma : luma;
        av_assert0(vive_sws_rotate_window(requested, p->available_lines, p->sliceY,
                                          p->sliceH, &first, &count));
        p->sliceY = first;
        p->sliceH = count;
    }
    return 0;
}

static int sws_bind_rows(SwsSlice *s, uint8_t *const src[], const int stride[],
                         int width, int ly, int lh, int cy, int ch, int relative)
{
    s->width = width;
    for (int i = 0; i < 4 && src[i]; i++) {
        SwsPlane *p = &s->plane[i];
        bool chroma = i == 1 || i == 2;
        int at = chroma ? cy : ly;
        uint64_t first, count, offset, bound;
        av_assert0(vive_sws_bind_window(p->sliceY, p->sliceH, p->available_lines,
                                       at, chroma ? ch : lh, &first, &count, &offset, &bound));
        p->sliceY = first;
        p->sliceH = count;
        /* Install typed pointers into FFmpeg's own table. */
        uint8_t *base = src[i] + (relative ? 0 : (ptrdiff_t)at * stride[i]);
        for (size_t j = 0; j < bound; j++)
            p->line[offset + j] = base + (ptrdiff_t)j * stride[i];
    }
    return 0;
}

static void sws_window_capacity(SwsInternal *c, int *luma, int *chroma)
{
    uint64_t l, v;
    av_assert0(vive_sws_ring_capacity((const uint8_t *)c->vLumFilterPos,
                                      (size_t)c->opts.dst_h * sizeof(*c->vLumFilterPos),
                                      (const uint8_t *)c->vChrFilterPos,
                                      (size_t)c->chrDstH * sizeof(*c->vChrFilterPos),
                                      c->vLumFilterSize, c->vChrFilterSize,
                                      c->chrSrcVSubSample, AV_HAVE_BIGENDIAN, &l, &v));
    *luma = l;
    *chroma = v;
}

static void sws_neutral_lines(SwsSlice *s, int n, int bpc)
{
    size_t len = bpc < 16 ? ((size_t)n + 1) * 2 : ((size_t)(n >> 1) + 1) * 4;
    for (int i = 0; i < 4; i++) {
        SwsPlane *p = &s->plane[i];
        for (int j = 0; j < p->available_lines; j++)
            av_assert0(vive_sws_neutral_line(p->line[j], len, bpc, n, AV_HAVE_BIGENDIAN));
    }
}

#include <swscale_storage.h>
#include <swscale_chain.h>
