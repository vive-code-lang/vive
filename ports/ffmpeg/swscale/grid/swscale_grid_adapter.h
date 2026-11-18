/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_grid.h>

static int swg_sample_storage(SwsInternal *c, int sw, int dw, int src_depth,
                              int dst_depth, int color_input, int *dst_stride)
{
    uint64_t scratch, pitch, source, target;
    av_assert0(vive_swg_storage_plan(sw, dw, src_depth, dst_depth, color_input,
                                    &scratch, &pitch, &source, &target));
    if (!FF_ALLOCZ_TYPED_ARRAY(c->formatConvBuffer, scratch))
        return AVERROR(ENOMEM);
    c->srcBpc = source;
    c->dstBpc = target;
    *dst_stride = pitch;
    return 0;
}

static SwsInternal *swg_ctx(uint64_t ctx) { return (SwsInternal *)(uintptr_t)ctx; }

bool ff_vive_swg_filter_taps(uint64_t filter, uint64_t axis, uint64_t *luma, uint64_t *chroma)
{
    const SwsFilter *f = (const SwsFilter *)(uintptr_t)filter;
    const SwsVector *l = axis ? f->lumV : f->lumH, *c = axis ? f->chrV : f->chrH;
    *luma = l ? (uint32_t)l->length : 0; *chroma = c ? (uint32_t)c->length : 0;
    return true;
}

bool ff_vive_swg_format(uint64_t ctx, uint64_t side, uint64_t *traits, uint64_t *h, uint64_t *v)
{
    SwsContext *s = &swg_ctx(ctx)->opts;
    enum AVPixelFormat fmt = side ? s->dst_format : s->src_format;
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(fmt);
    unsigned layout = 0;
    switch (fmt) {
    case AV_PIX_FMT_RGB8: case AV_PIX_FMT_BGR8:
    case AV_PIX_FMT_RGB4_BYTE: case AV_PIX_FMT_BGR4_BYTE: layout = 8; break;
    case AV_PIX_FMT_X2RGB10LE: case AV_PIX_FMT_X2BGR10LE: layout = 16; break;
    case AV_PIX_FMT_RGB4: case AV_PIX_FMT_BGR4: layout = 32; break;
    default: break;
    }
    *traits = !!isAnyRGB(fmt) | (!!isPlanarRGB(fmt) << 1) | (!!isFloat(fmt) << 2) | layout
            | (uint64_t)desc->comp[0].depth << 8 | (uint64_t)desc->comp[0].step << 16
            | (uint64_t)desc->nb_components << 24;
    *h = desc->log2_chroma_w; *v = desc->log2_chroma_h;
    return true;
}

bool ff_vive_swg_options(uint64_t ctx, uint64_t *flags, uint64_t *dither)
{
    SwsContext *s = &swg_ctx(ctx)->opts;
    *flags = (uint32_t)s->flags; *dither = (uint32_t)s->dither;
    return true;
}

bool ff_vive_swg_first_grid(uint64_t ctx, uint64_t sx, uint64_t sy, uint64_t dx, uint64_t dy, uint64_t align)
{
    SwsInternal *c = swg_ctx(ctx);
    c->chrSrcHSubSample = sx; c->chrSrcVSubSample = sy;
    c->chrDstHSubSample = dx; c->chrDstVSubSample = dy;
    c->dst_slice_align = align;
    return true;
}

bool ff_vive_swg_flags(uint64_t ctx, uint64_t flags)
{
    swg_ctx(ctx)->opts.flags = (int)flags;
    return true;
}

bool ff_vive_swg_dither(uint64_t ctx, uint64_t dither)
{
    swg_ctx(ctx)->opts.dither = dither;
    return true;
}

bool ff_vive_swg_grid(uint64_t ctx, uint64_t sx, uint64_t sy, uint64_t dx, uint64_t drop,
                      uint64_t cw, uint64_t ch, uint64_t tw, uint64_t th)
{
    SwsInternal *c = swg_ctx(ctx);
    c->chrSrcHSubSample = sx; c->chrSrcVSubSample = sy; c->chrDstHSubSample = dx; c->vChrDrop = drop;
    c->chrSrcW = cw; c->chrSrcH = ch; c->chrDstW = tw; c->chrDstH = th;
    return true;
}

bool ff_vive_swg_notice(uint64_t ctx, uint64_t event)
{
    SwsInternal *c = swg_ctx(ctx);
    const char *fmt = av_get_pix_fmt_name(c->opts.dst_format);
    switch (event) {
    case 0: av_log(c, AV_LOG_DEBUG, "Forcing full internal H chroma due to odd output size\n"); break;
    case 1: av_log(c, AV_LOG_DEBUG, "Forcing full internal H chroma due to input having non subsampled chroma\n"); break;
    case 2: av_log(c, AV_LOG_DEBUG, "Desired dithering only supported in full chroma interpolation for destination format '%s'\n", fmt); break;
    case 3: av_log(c, AV_LOG_DEBUG, "Ordered dither is not supported in full chroma interpolation for destination format '%s'\n", fmt); break;
    case 4: av_log(c, AV_LOG_DEBUG, "%s output is not supported with half chroma resolution, switching to full\n", fmt); break;
    case 5: av_log(c, AV_LOG_WARNING, "full chroma interpolation for destination format '%s' not yet implemented\n", fmt); break;
    }
    return true;
}

static int swg_chroma(SwsInternal *c, SwsFilter *src, SwsFilter *dst, int *horizontal, int *vertical)
{
    uint64_t flags, h, v;
    const SwsContext *s = &c->opts;
    av_assert0(vive_swg_chroma((uintptr_t)c, (uintptr_t)src, (uintptr_t)dst,
                               s->src_w, s->src_h, s->dst_w, s->dst_h, &flags, &h, &v));
    *horizontal = h; *vertical = v;
    return (int)flags;
}

static int swg_phase(SwsInternal *c, int flags, int cpu_flags, int uses_h_filter)
{
    uint64_t mmx, warning, lx, ly, cx, cy, ok;
    const SwsContext *s = &c->opts;
    int custom = uses_h_filter || isNBPS(s->src_format) || is16BPS(s->src_format) || isAnyRGB(s->src_format);
    unsigned capabilities = !!INLINE_MMXEXT(cpu_flags) | (!!INLINE_MMX(cpu_flags) << 1) | (custom << 2);
    av_assert0(vive_swg_phase(s->src_w, s->src_h, s->dst_w, s->dst_h,
                              c->chrSrcW, c->chrSrcH, c->chrDstW, c->chrDstH,
                              (uint32_t)flags, capabilities, c->srcBpc, c->dstBpc,
                              &mmx, &warning, &lx, &ly, &cx, &cy, &ok));
    c->canMMXEXTBeUsed = mmx;
    if (warning)
        av_log(c, AV_LOG_INFO, "output width is not a multiple of 32 -> no MMXEXT scaler\n");
    if (!ok)
        return AVERROR_PATCHWELCOME;
    c->lumXInc = lx; c->lumYInc = ly; c->chrXInc = cx; c->chrYInc = cy;
    return 0;
}
