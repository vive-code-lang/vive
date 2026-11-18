/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_sws_schedule.h>
#include <swscale_plane_span.h>
#if CONFIG_LIBVIVE_SWSCALE_OUTPUT
#include <swscale_output_rows.h>
#endif

typedef struct ViveScaleRows {
    SwsInternal *c;
    SwsSlice *ring;
    const uint8_t *const *input;
    const int *input_stride;
    uint8_t *const *out;
    const int *output_stride;
    uint8_t *planes[4];
    int pitch[4];
#if CONFIG_LIBVIVE_SWSCALE_OUTPUT
    SwsoOutput window;
    const SwsoOutput *outer;
#endif
    yuv2planar1_fn plane1;
    yuv2planarX_fn planeX;
    yuv2interleavedX_fn nv12;
    yuv2packed1_fn packed1;
    yuv2packed2_fn packed2;
    yuv2packedX_fn packedX;
    yuv2anyX_fn anyX;
} ViveScaleRows;

static ViveScaleRows *sws_rows(uint64_t job)
{
    return (ViveScaleRows *)(uintptr_t)job;
}

bool ff_vive_sws_row_geometry(uint64_t job, uint64_t *sh, uint64_t *ch, uint64_t *dh,
                              uint64_t *sv, uint64_t *dv, uint64_t *lt, uint64_t *ct)
{
    SwsInternal *c = sws_rows(job)->c;
    *sh = c->opts.src_h;
    *ch = c->chrSrcH;
    *dh = c->opts.dst_h;
    *sv = c->chrSrcVSubSample;
    *dv = c->chrDstVSubSample;
    *lt = c->vLumFilterSize;
    *ct = c->vChrFilterSize;
    return true;
}

bool ff_vive_sws_row_stages(uint64_t job, uint64_t *l, uint64_t *v, uint64_t *n)
{
    SwsInternal *c = sws_rows(job)->c;
    *l = c->descIndex[0];
    *v = c->descIndex[1];
    *n = c->numDesc;
    return true;
}

bool ff_vive_sws_row_windows(uint64_t job, uint64_t *ly, uint64_t *lh, uint64_t *ln,
                             uint64_t *cy, uint64_t *ch, uint64_t *cn)
{
    SwsPlane *p = sws_rows(job)->ring->plane;
    *ly = p[0].sliceY;
    *lh = p[0].sliceH;
    *ln = p[0].available_lines;
    *cy = p[1].sliceY;
    *ch = p[1].sliceH;
    *cn = p[1].available_lines;
    return true;
}

bool ff_vive_sws_row_rebase(uint64_t job, uint64_t chroma, uint64_t first)
{
    SwsPlane *p = sws_rows(job)->ring->plane;
    int a = chroma ? 1 : 0, b = chroma ? 2 : 3;
    p[a].sliceY = p[b].sliceY = first;
    p[a].sliceH = p[b].sliceH = 0;
    return true;
}

bool ff_vive_sws_row_rotate(uint64_t job, uint64_t lum, uint64_t chr)
{
    ff_rotate_slice(sws_rows(job)->ring, lum, chr);
    return true;
}

bool ff_vive_sws_row_process(uint64_t job, uint64_t index, uint64_t y, uint64_t rows)
{
    SwsInternal *c = sws_rows(job)->c;
    SwsFilterDescriptor *stage = &c->desc[index];
    stage->process(c, stage, y, rows);
    return true;
}

bool ff_vive_sws_row_dither(uint64_t job, uint64_t y, uint64_t ly, uint64_t cy, uint64_t enabled)
{
    SwsInternal *c = sws_rows(job)->c;
#if HAVE_MMX_INLINE
    ff_updateMMXDitherTables(c, y);
    c->dstW_mmx = c->opts.dst_w;
#endif
    if (enabled) {
        c->lumDither8 = ff_dither_8x8_128[ly];
        c->chrDither8 = ff_dither_8x8_128[cy];
    }
    return true;
}

bool ff_vive_sws_row_final(uint64_t job)
{
    ViveScaleRows *s = sws_rows(job);
    ff_sws_init_output_funcs(s->c, &s->plane1, &s->planeX, &s->nv12, &s->packed1,
                             &s->packed2, &s->packedX, &s->anyX);
    ff_init_vscale_pfn(s->c, s->plane1, s->planeX, s->nv12, s->packed1,
                       s->packed2, s->packedX, s->anyX, 0);
    return true;
}

bool ff_vive_sws_schedule_state(uint64_t h, uint64_t *target_h, uint64_t *packed, uint64_t *drop,
                                uint64_t *sv, uint64_t *dv, uint64_t *dither,
                                uint64_t *y, uint64_t *lum, uint64_t *chr)
{
    SwsInternal *c = sws_rows(h)->c;
    *target_h = c->opts.dst_h;
    *packed = !!isPacked(c->opts.src_format);
    *drop = c->vChrDrop;
    *sv = c->chrSrcVSubSample;
    *dv = c->chrDstVSubSample;
    *dither = isNBPS(c->opts.src_format) || is16BPS(c->opts.src_format);
    *y = c->dstY;
    *lum = c->lastInLumBuf;
    *chr = c->lastInChrBuf;
    return true;
}

bool ff_vive_sws_schedule_input(uint64_t h, uint64_t plane, uint64_t source, uint64_t shift)
{
    ViveScaleRows *j = sws_rows(h);
    j->planes[plane] = (uint8_t *)j->input[source];
    j->pitch[plane] = j->input_stride[source] * (1 << shift);
    return true;
}

bool ff_vive_sws_schedule_prepare(uint64_t h, uint64_t dither, uint64_t first)
{
    ViveScaleRows *j = sws_rows(h);
    SwsInternal *c = j->c;
    if (c->opts.flags & SWS_PRINT_INFO) {
        SwsInternal *parent = c->parent ? sws_internal(c->parent) : c;
        uintptr_t destinations = 0;
        for (int i = 0; i < 4; i++) destinations |= j->output_stride[i];
        if ((destinations & 15) && !atomic_exchange_explicit(&parent->stride_unaligned_warned, 1, memory_order_relaxed))
            av_log(c, AV_LOG_WARNING, "Warning: dstStride is not aligned!\n"
                                      "         ->cannot do aligned memory accesses anymore\n");
#if ARCH_X86 && HAVE_MMXEXT
        uintptr_t all = destinations;
        for (int i = 0; i < 4; i++) {
            all |= (uintptr_t)j->pitch[i];
            if (i < 3) all |= (uintptr_t)j->planes[i] | (uintptr_t)j->out[i];
        }
        if ((all & 15) && (av_get_cpu_flags() & AV_CPU_FLAG_SSE2) &&
            !atomic_exchange_explicit(&parent->stride_unaligned_warned, 1, memory_order_relaxed))
            av_log(c, AV_LOG_WARNING, "Warning: data is not aligned! This can lead to a speed loss\n");
#endif
    }
    if (!dither) c->chrDither8 = c->lumDither8 = sws_pb_64;
    if (first) j->ring->width = c->opts.dst_w;
    ff_init_vscale_pfn(c, j->plane1, j->planeX, j->nv12, j->packed1, j->packed2,
                       j->packedX, j->anyX, c->use_mmx_vfilter);
    return true;
}

bool ff_vive_sws_schedule_bind(uint64_t h, uint64_t output, uint64_t relative,
                               uint64_t y, uint64_t rows, uint64_t cy, uint64_t ch)
{
    ViveScaleRows *j = sws_rows(h);
    SwsInternal *c = j->c;
    SwsSlice *s = &c->slice[output ? c->numSlice - 1 : 0];
    uint8_t **data = output ? (uint8_t **)j->out : j->planes;
    const int *pitches = output ? j->output_stride : j->pitch;
    int width = output ? c->opts.dst_w : c->opts.src_w;
    ff_init_slice_from_src(s, data, pitches, width, y, rows, cy, ch, relative);
#if CONFIG_LIBVIVE_SWSCALE_OUTPUT
    if (output) {
        j->outer = ff_vive_sws_output_window;
        swso_output_rows(&j->window, c, j->out, j->output_stride, rows);
        ff_vive_sws_output_window = &j->window;
    }
#endif
    return true;
}

bool ff_vive_sws_schedule_alpha(uint64_t h, uint64_t *bytes, uint64_t *bits,
                                uint64_t *floating, uint64_t *big)
{
    SwsInternal *c = sws_rows(h)->c;
    enum AVPixelFormat fmt = c->opts.dst_format;
    *bytes = *bits = *floating = *big = 0;
    if (isPlanar(fmt) && isALPHA(fmt) && !c->needAlpha) {
        const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(fmt);
        *bytes = (is16BPS(fmt) || isNBPS(fmt)) ? 2 : is32BPS(fmt) ? 4 : 1;
        *bits = desc->comp[3].depth;
        *floating = !!(desc->flags & AV_PIX_FMT_FLAG_FLOAT);
        *big = !!isBE(fmt);
    }
    return true;
}

bool ff_vive_sws_schedule_output_alpha(uint64_t h, uint64_t y, uint64_t rows,
                                       uint64_t bytes, uint64_t value, uint64_t big)
{
    if (!rows) return true;
    ViveScaleRows *j = sws_rows(h);
    int pitch = j->output_stride[3], width = j->c->opts.dst_w;
    VivePlaneSpan span = vive_plane_span(rows, pitch, (size_t)width * bytes);
    return vive_sws_fill_alpha(j->out[3] + (ptrdiff_t)y * pitch + span.low, span.len, -span.low,
                               pitch, width, rows, bytes, value, big);
}

bool ff_vive_sws_schedule_store(uint64_t h, uint64_t y, uint64_t lum, uint64_t chr)
{
    ViveScaleRows *j = sws_rows(h);
#if HAVE_MMXEXT_INLINE
    if (av_get_cpu_flags() & AV_CPU_FLAG_MMXEXT)
        __asm__ volatile ("sfence" ::: "memory");
#endif
    emms_c();
    j->c->dstY = y;
    j->c->lastInLumBuf = lum;
    j->c->lastInChrBuf = chr;
#if CONFIG_LIBVIVE_SWSCALE_OUTPUT
    ff_vive_sws_output_window = j->outer;
#endif
    return true;
}

int ff_swscale(SwsInternal *c, const uint8_t *const src[], const int sp[], int sy, int sh,
               uint8_t *const dst[], const int dp[], int dy, int dh)
{
    ViveScaleRows j = { .c = c, .ring = &c->slice[c->numSlice - 2], .input = src, .input_stride = sp,
                         .out = dst, .output_stride = dp, .plane1 = c->yuv2plane1, .planeX = c->yuv2planeX,
                         .nv12 = c->yuv2nv12cX, .packed1 = c->yuv2packed1, .packed2 = c->yuv2packed2,
                         .packedX = c->yuv2packedX, .anyX = c->yuv2anyX };
    uint64_t result;
    av_assert0(vive_sws_schedule((uintptr_t)&j, (const uint8_t *)c->vLumFilterPos,
                                (size_t)c->opts.dst_h * sizeof(*c->vLumFilterPos),
                                (const uint8_t *)c->vChrFilterPos, (size_t)c->chrDstH * sizeof(*c->vChrFilterPos),
                                sy, sh, dy, dh, AV_HAVE_BIGENDIAN, &result));
    return (int)result;
}
